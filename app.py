from __future__ import annotations

import ipaddress
import json
import os
import re
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path


ROOT = Path(__file__).resolve().parent
HOST = os.environ.get("HOST", "0.0.0.0")
PORT = int(os.environ.get("PORT", "8765"))
APP_VERSION = "2.14.0"
USER_AGENT = "sukaX/2.14 (public-records lookup)"
LOCAL_PART_RE = re.compile(r"^[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+$")

DNS_CACHE: dict[tuple[str, str], tuple[float, dict]] = {}
DNS_CACHE_LOCK = threading.Lock()
DNS_CACHE_MAX_ENTRIES = 8192

RATE_LIMIT_WINDOW_SEC = 60
RATE_LIMIT_MAX_REQUESTS = 25
RATE_LIMIT_BUCKETS: dict[str, deque[float]] = {}
RATE_LIMIT_LOCK = threading.Lock()

COMMON_MAIL_PROVIDERS: dict[str, dict[str, str]] = {
    "gmail.com": {"provider": "Google Workspace / Gmail", "category": "Genel E-posta", "notes": "Genişletilmiş seçicilerle DKIM, SPF, DMARC, MTA-STS ve TLS-RPT kontrol edilir."},
    "googlemail.com": {"provider": "Google Workspace / Gmail", "category": "Genel E-posta", "notes": "Gmail takma alan adı."},
    "outlook.com": {"provider": "Microsoft 365 / Outlook", "category": "Genel E-posta", "notes": "selector1 / selector2 DKIM ve SPF/DMARC kayıtları incelenir."},
    "hotmail.com": {"provider": "Microsoft 365 / Hotmail", "category": "Genel E-posta", "notes": "Microsoft tüketici posta altyapısı."},
    "live.com": {"provider": "Microsoft 365 / Live", "category": "Genel E-posta", "notes": "Microsoft tüketici posta altyapısı."},
    "msn.com": {"provider": "Microsoft 365 / MSN", "category": "Genel E-posta", "notes": "Microsoft posta altyapısı."},
    "yahoo.com": {"provider": "Yahoo Mail", "category": "Genel E-posta", "notes": "Yahoo posta ve SPF/DMARC kayıtları incelenir."},
    "ymail.com": {"provider": "Yahoo Mail", "category": "Genel E-posta", "notes": "Yahoo takma alan adı."},
    "icloud.com": {"provider": "Apple iCloud Mail", "category": "Genel E-posta", "notes": "Apple posta altyapısı."},
    "me.com": {"provider": "Apple iCloud Mail", "category": "Genel E-posta", "notes": "Apple posta takma alan adı."},
    "mac.com": {"provider": "Apple iCloud Mail", "category": "Genel E-posta", "notes": "Eski Apple posta alan adı."},
    "proton.me": {"provider": "Proton Mail", "category": "Gizlilik Odaklı E-posta", "notes": "protonmail / protonmail2 / protonmail3 seçicileri kontrol edilir."},
    "protonmail.com": {"provider": "Proton Mail", "category": "Gizlilik Odaklı E-posta", "notes": "protonmail / protonmail2 / protonmail3 seçicileri kontrol edilir."},
    "pm.me": {"provider": "Proton Mail", "category": "Gizlilik Odaklı E-posta", "notes": "Proton kısa alan adı."},
    "tutanota.com": {"provider": "Tuta / Tutanota", "category": "Gizlilik Odaklı E-posta", "notes": "Tuta posta altyapısı."},
    "tuta.com": {"provider": "Tuta / Tutanota", "category": "Gizlilik Odaklı E-posta", "notes": "Tuta posta altyapısı."},
    "yandex.com": {"provider": "Yandex Mail", "category": "Genel E-posta", "notes": "yandex seçicisi ve Yandex MX/SPF kayıtları incelenir."},
    "yandex.ru": {"provider": "Yandex Mail", "category": "Genel E-posta", "notes": "Yandex posta altyapısı."},
    "yandex.com.tr": {"provider": "Yandex Mail TR", "category": "Genel E-posta", "notes": "Yandex Türkiye posta altyapısı."},
    "zoho.com": {"provider": "Zoho Mail", "category": "Kurumsal / Bulut E-posta", "notes": "zoho seçicisi ve Zoho kayıtları incelenir."},
    "fastmail.com": {"provider": "Fastmail", "category": "Özel / Gizlilik E-posta", "notes": "Fastmail DNS ve e-posta güvenliği kayıtları."},
    "gmx.com": {"provider": "GMX Mail", "category": "Genel E-posta", "notes": "GMX posta altyapısı."},
    "gmx.de": {"provider": "GMX Mail DE", "category": "Genel E-posta", "notes": "GMX Almanya posta altyapısı."},
    "mail.ru": {"provider": "Mail.ru", "category": "Genel E-posta", "notes": "Mail.ru posta altyapısı."},
    "aol.com": {"provider": "AOL Mail", "category": "Genel E-posta", "notes": "AOL posta altyapısı."},
}

COUNTRY_PREFIX_MAP: dict[str, tuple[str, str]] = {
    "1": ("ABD / Kanada", "US/CA"),
    "7": ("Rusya / Kazakistan", "RU/KZ"),
    "20": ("Mısır", "EG"),
    "27": ("Güney Afrika", "ZA"),
    "30": ("Yunanistan", "GR"),
    "31": ("Hollanda", "NL"),
    "32": ("Belçika", "BE"),
    "33": ("Fransa", "FR"),
    "34": ("İspanya", "ES"),
    "36": ("Macaristan", "HU"),
    "39": ("İtalya", "IT"),
    "40": ("Romanya", "RO"),
    "41": ("İsviçre", "CH"),
    "43": ("Avusturya", "AT"),
    "44": ("Birleşik Krallık", "GB"),
    "45": ("Danimarka", "DK"),
    "46": ("İsveç", "SE"),
    "47": ("Norveç", "NO"),
    "48": ("Polonya", "PL"),
    "49": ("Almanya", "DE"),
    "52": ("Meksika", "MX"),
    "54": ("Arjantin", "AR"),
    "55": ("Brezilya", "BR"),
    "60": ("Malezya", "MY"),
    "61": ("Avustralya", "AU"),
    "62": ("Endonezya", "ID"),
    "63": ("Filipinler", "PH"),
    "64": ("Yeni Zelanda", "NZ"),
    "65": ("Singapur", "SG"),
    "66": ("Tayland", "TH"),
    "81": ("Japonya", "JP"),
    "82": ("Güney Kore", "KR"),
    "84": ("Vietnam", "VN"),
    "86": ("Çin", "CN"),
    "90": ("Türkiye", "TR"),
    "91": ("Hindistan", "IN"),
    "92": ("Pakistan", "PK"),
    "93": ("Afganistan", "AF"),
    "94": ("Sri Lanka", "LK"),
    "98": ("İran", "IR"),
    "212": ("Fas", "MA"),
    "213": ("Cezayir", "DZ"),
    "216": ("Tunus", "TN"),
    "351": ("Portekiz", "PT"),
    "352": ("Lüksemburg", "LU"),
    "353": ("İrlanda", "IE"),
    "358": ("Finlandiya", "FI"),
    "370": ("Litvanya", "LT"),
    "371": ("Letonya", "LV"),
    "372": ("Estonya", "EE"),
    "380": ("Ukrayna", "UA"),
    "420": ("Çekya", "CZ"),
    "421": ("Slovakya", "SK"),
    "880": ("Bangladeş", "BD"),
    "966": ("Suudi Arabistan", "SA"),
    "971": ("Birleşik Arap Emirlikleri", "AE"),
    "972": ("İsrail", "IL"),
    "994": ("Azerbaycan", "AZ"),
    "995": ("Gürcistan", "GE"),
}


class LookupError(Exception):
    pass


def allow_request(client_ip: str) -> bool:
    now = time.monotonic()
    cutoff = now - RATE_LIMIT_WINDOW_SEC
    with RATE_LIMIT_LOCK:
        bucket = RATE_LIMIT_BUCKETS.get(client_ip)
        if bucket is None:
            bucket = deque()
            RATE_LIMIT_BUCKETS[client_ip] = bucket
        while bucket and bucket[0] <= cutoff:
            bucket.popleft()
        if len(bucket) >= RATE_LIMIT_MAX_REQUESTS:
            return False
        bucket.append(now)
        if len(RATE_LIMIT_BUCKETS) > 8192:
            stale_keys = [k for k, q in RATE_LIMIT_BUCKETS.items() if not q or q[-1] <= cutoff]
            for k in stale_keys[:2048]:
                RATE_LIMIT_BUCKETS.pop(k, None)
        return True


def parse_domain(value: object) -> str:
    if not isinstance(value, str):
        raise LookupError("Alan adını metin olarak gir.")
    raw_domain = value.strip().rstrip(".")
    if not raw_domain or "://" in raw_domain or "/" in raw_domain:
        raise LookupError("Yalnızca alan adını gir; URL veya yol ekleme.")
    try:
        domain = raw_domain.encode("idna").decode("ascii").lower()
    except UnicodeError as exc:
        raise LookupError("Alan adı geçerli bir biçimde değil.") from exc
    labels = domain.split(".")
    if (
        len(domain) > 253
        or len(labels) < 2
        or any(not label or len(label) > 63 for label in labels)
        or any(not re.fullmatch(r"[a-z0-9](?:[a-z0-9-]*[a-z0-9])?", label) for label in labels)
    ):
        raise LookupError("Geçerli bir genel alan adı gir.")
    try:
        ipaddress.ip_address(domain)
    except ValueError:
        return domain
    raise LookupError("Bu bir IP adresi; IP analiz sekmesini kullan.")


def parse_ip(value: object) -> ipaddress.IPv4Address | ipaddress.IPv6Address:
    if not isinstance(value, str):
        raise LookupError("IP adresini metin olarak gir.")
    try:
        address = ipaddress.ip_address(value.strip())
    except ValueError as exc:
        raise LookupError("IPv4 veya IPv6 adresi geçerli görünmüyor.") from exc
    if not address.is_global:
        raise LookupError("Yalnızca genel internette yönlendirilebilir IP adresleri sorgulanabilir.")
    return address


def parse_email(value: object) -> tuple[str, str, str]:
    if not isinstance(value, str):
        raise LookupError("E-posta adresini metin olarak gir.")
    email = value.strip()
    if len(email) > 254 or email.count("@") != 1:
        raise LookupError("Geçerli bir e-posta biçimi gir.")
    local, raw_domain = email.rsplit("@", 1)
    if (
        not local
        or len(local) > 64
        or local.startswith(".")
        or local.endswith(".")
        or ".." in local
        or not LOCAL_PART_RE.fullmatch(local)
    ):
        raise LookupError("E-posta adresinin kullanıcı adı kısmı geçerli görünmüyor.")
    domain = parse_domain(raw_domain)
    return f"{local}@{domain}", local, domain


def analyze_email_local_part(local: str, domain: str) -> dict:
    provider_meta = COMMON_MAIL_PROVIDERS.get(domain)
    plus_tag = local.split("+", 1)[1] if "+" in local else None
    has_dots = "." in local
    has_numbers = any(ch.isdigit() for ch in local)
    length = len(local)
    patterns = []
    if plus_tag:
        patterns.append("Alt adres / etiket (+)")
    if has_dots:
        patterns.append("Noktalı ayrım (.)")
    if has_numbers:
        patterns.append("Rakam içeriyor")
    if re.fullmatch(r"[a-z]+\.[a-z]+", local.lower()):
        patterns.append("Ad.Soyad biçimi")
    if re.fullmatch(r"[a-z]+[_-][a-z]+", local.lower()):
        patterns.append("Ayraçlı kullanıcı adı")
    return {
        "local_part": local,
        "length": length,
        "plus_tag": plus_tag,
        "has_dots": has_dots,
        "has_numbers": has_numbers,
        "patterns": patterns,
        "provider_profile": provider_meta or {
            "provider": "Özel / Kurumsal veya Diğer Sağlayıcı",
            "category": "Domain Bazlı E-posta",
            "notes": "Tüm sağlayıcılar için MX, SPF, DMARC, DKIM, BIMI, MTA-STS ve TLS-RPT kayıtları kontrol edilir.",
        },
    }


def parse_phone(value: object) -> str:
    if not isinstance(value, str):
        raise LookupError("Telefon numarasını metin olarak gir.")
    raw = value.strip()
    if not raw or len(raw) > 32 or not re.fullmatch(r"[+0-9().\-\s]+", raw):
        raise LookupError("Telefon numarası biçimini kontrol et.")
    compact = re.sub(r"[().\-\s]", "", raw)
    if compact.startswith("00"):
        compact = "+" + compact[2:]
    if not compact.startswith("+"):
        raise LookupError("Ülke koduyla birlikte uluslararası biçimde gir; ör. +905xxxxxxxxx.")
    digits = compact[1:]
    if not re.fullmatch(r"[1-9][0-9]{7,14}", digits):
        raise LookupError("Uluslararası numara + ve 8–15 rakam biçiminde olmalı.")
    return "+" + digits


def detect_local_phone_prefix(digits: str) -> dict:
    for length in (3, 2, 1):
        prefix = digits[:length]
        if prefix in COUNTRY_PREFIX_MAP:
            country_name, country_code = COUNTRY_PREFIX_MAP[prefix]
            subscriber = digits[length:]
            tr_hint = None
            if prefix == "90" and subscriber.startswith("5") and len(subscriber) == 10:
                tr_hint = f"TR Mobil blok başlangıcı: 0{subscriber[:3]}"
            elif prefix == "90" and len(subscriber) == 10:
                tr_hint = f"TR Sabit alan kodu: 0{subscriber[:3]}"
            return {
                "matched": True,
                "country_prefix": f"+{prefix}",
                "country_name": country_name,
                "country_code": country_code,
                "subscriber_length": len(subscriber),
                "local_hint": tr_hint,
            }
    return {
        "matched": False,
        "country_prefix": None,
        "country_name": None,
        "country_code": None,
        "subscriber_length": len(digits),
        "local_hint": None,
    }


def http_text(url: str, *, headers: dict[str, str] | None = None, timeout: int = 8, max_bytes: int = 2_000_000) -> str:
    request_headers = {"User-Agent": USER_AGENT, "Accept": "*/*"}
    if headers:
        request_headers.update(headers)
    request = urllib.request.Request(url, headers=request_headers)
    with urllib.request.urlopen(request, timeout=timeout) as response:
        data = response.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise ValueError("Public data response exceeded its size limit")
    return data.decode("utf-8", errors="replace")


def http_json(url: str, *, headers: dict[str, str] | None = None, timeout: int = 8, max_bytes: int = 2_000_000):
    request_headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        request_headers.update(headers)
    request = urllib.request.Request(url, headers=request_headers)
    with urllib.request.urlopen(request, timeout=timeout) as response:
        data = response.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise ValueError("Public data response exceeded its size limit")
    return json.loads(data.decode("utf-8"))


def phone_validation_lookup(phone: str, api_key: str) -> dict:
    query = urllib.parse.urlencode({"api_key": api_key, "phone": phone[1:]})
    try:
        data = http_json(f"https://phonevalidation.abstractapi.com/v1/?{query}", timeout=12)
        if not isinstance(data, dict):
            return {"status": "error", "message": "Telefon kaynağı beklenmeyen bir yanıt verdi."}
        phone_format = data.get("phone_format") if isinstance(data.get("phone_format"), dict) else {}
        carrier_data = data.get("phone_carrier") if isinstance(data.get("phone_carrier"), dict) else {}
        location_data = data.get("phone_location") if isinstance(data.get("phone_location"), dict) else {}
        return {
            "status": "ok",
            "valid": data.get("valid", data.get("phone_validation", {}).get("is_valid") if isinstance(data.get("phone_validation"), dict) else None),
            "international_format": data.get("international_format") or phone_format.get("international"),
            "national_format": data.get("local_format") or phone_format.get("national"),
            "country_code": data.get("country_code") or location_data.get("country_code"),
            "country_name": data.get("country_name") or location_data.get("country_name"),
            "country_prefix": data.get("country_prefix") or location_data.get("country_prefix"),
            "carrier": data.get("carrier") or carrier_data.get("name"),
            "line_type": data.get("line_type") or carrier_data.get("line_type"),
        }
    except urllib.error.HTTPError as exc:
        messages = {
            401: "Abstract API anahtarı kabul edilmedi.",
            403: "Abstract API isteği reddetti; plan veya anahtar erişimini kontrol et.",
            429: "Abstract API sorgu sınırına ulaşıldı.",
        }
        return {"status": "error", "message": messages.get(exc.code, f"Telefon kaynağı yanıt vermedi (HTTP {exc.code}).")}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": "error", "message": "Telefon metadata kaynağına şu anda ulaşılamıyor."}


def phone_report(value: object, payload: dict | None = None) -> dict:
    phone = parse_phone(value)
    payload = payload or {}
    local_meta = detect_local_phone_prefix(phone[1:])
    api_key = payload.get("phone_api_key")
    enabled = payload.get("check_phone_api") is True and payload.get("phone_consent") is True and isinstance(api_key, str) and bool(api_key.strip())
    lookup = phone_validation_lookup(phone, api_key.strip()) if enabled else {"status": "skipped", "message": "Harici telefon sorgusu seçilmedi."}
    sources = ["Yerel E.164 & ülke kodu analizi"]
    if enabled:
        sources.append("Abstract Phone Validation API")
    return {
        "mode": "phone",
        "phone": phone,
        "checked_at": datetime.now(timezone.utc).isoformat(),
        "format": {"e164": phone, "syntax_valid": True, "local_prefix": local_meta},
        "phone_intel": lookup,
        "sources": sources,
    }


def txt_value(raw: str) -> str:
    pieces = re.findall(r'"((?:\\.|[^"\\])*)"', raw)
    if pieces:
        return "".join(pieces).replace(r"\"", '"').replace(r"\\", "\\")
    return raw.strip('"')


def dns_query(name: str, record_type: str) -> dict:
    record_type = record_type.upper()
    cache_key = (name.rstrip(".").lower(), record_type)
    now = time.monotonic()
    with DNS_CACHE_LOCK:
        cached = DNS_CACHE.get(cache_key)
        if cached:
            expires_at, cached_result = cached
            if expires_at > now:
                return {**cached_result, "values": cached_result["values"][:], "cache_hit": True, "cache_ttl": max(0, int(expires_at - now))}
            DNS_CACHE.pop(cache_key, None)

    query = urllib.parse.urlencode({"name": name, "type": record_type, "do": "true", "cd": "false"})
    try:
        result = http_json(f"https://cloudflare-dns.com/dns-query?{query}", headers={"Accept": "application/dns-json"})
        answers = result.get("Answer", [])
        values = [txt_value(item.get("data", "")) if record_type == "TXT" else item.get("data", "") for item in answers]
        ttls = [item.get("TTL") for item in answers if isinstance(item.get("TTL"), int) and item.get("TTL") > 0]
        cache_ttl = min(ttls) if ttls else 0
        if not cache_ttl and not answers:
            authority = result.get("Authority", [])
            negative_ttls = []
            for item in (authority if isinstance(authority, list) else []):
                if isinstance(item, dict) and item.get("type") == 6 and isinstance(item.get("TTL"), int) and item["TTL"] > 0:
                    minimum = item.get("data", "").split()[-1:]
                    if minimum and minimum[0].isdigit():
                        negative_ttls.append(min(item["TTL"], int(minimum[0])))
            cache_ttl = min(negative_ttls) if negative_ttls else 0
        cache_ttl = min(cache_ttl, 300 if not answers else 3600)
        response = {
            "status": result.get("Status"),
            "values": values,
            "dnssec_authenticated": result.get("AD") if isinstance(result.get("AD"), bool) else None,
            "cache_hit": False,
            "cache_ttl": cache_ttl,
        }
        if cache_ttl:
            expires_at = time.monotonic() + cache_ttl
            with DNS_CACHE_LOCK:
                if len(DNS_CACHE) >= DNS_CACHE_MAX_ENTRIES:
                    for old_key, (expiry, _) in list(DNS_CACHE.items()):
                        if expiry <= time.monotonic():
                            DNS_CACHE.pop(old_key, None)
                    if len(DNS_CACHE) >= DNS_CACHE_MAX_ENTRIES:
                        DNS_CACHE.pop(next(iter(DNS_CACHE)))
                DNS_CACHE[cache_key] = (expires_at, response)
        return response
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": None, "values": [], "dnssec_authenticated": None, "cache_hit": False, "cache_ttl": 0, "error": "DNS sorgusu şu anda yanıt vermedi."}


def hackertarget_host_lookup(domain: str) -> list[dict]:
    try:
        raw = http_text(f"https://api.hackertarget.com/hostsearch/?q={urllib.parse.quote(domain)}", timeout=10, max_bytes=2_000_000)
        if not raw or raw.startswith("error") or "API count exceeded" in raw:
            return []
        entries: list[dict] = []
        seen_hosts: set[str] = set()
        for line in raw.splitlines():
            parts = [p.strip() for p in line.split(",")]
            host = parts[0].lower().rstrip(".") if parts else ""
            ip_val = parts[1] if len(parts) > 1 else None
            if (host == domain or host.endswith("." + domain)) and host not in seen_hosts:
                seen_hosts.add(host)
                entries.append({"host": host, "ip": ip_val})
        return entries[:600]
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return []


def certificate_transparency_lookup(domain: str) -> dict:
    query = urllib.parse.urlencode({"q": f"%.{domain}", "output": "json"})
    try:
        rows = http_json(f"https://crt.sh/?{query}", timeout=15, max_bytes=5_000_000)
        if not isinstance(rows, list):
            return {"available": False, "names": [], "message": "Sertifika şeffaflığı kaynağı beklenmeyen yanıt verdi."}
        names: set[str] = set()
        wildcard_count = 0
        certificates = []
        seen_ids: set[str] = set()
        for row in rows[:30_000]:
            cert_names = []
            for candidate in str(row.get("name_value", "")).splitlines():
                raw_cand = candidate.strip().lower().rstrip(".")
                if "*." in raw_cand:
                    wildcard_count += 1
                name = raw_cand.removeprefix("*.")
                if name == domain or name.endswith("." + domain):
                    names.add(name)
                    cert_names.append(name)
            cert_id = str(row.get("id", ""))
            if cert_names and cert_id not in seen_ids and len(certificates) < 400:
                seen_ids.add(cert_id)
                certificates.append({
                    "id": cert_id,
                    "common_name": row.get("common_name"),
                    "issuer": row.get("issuer_name"),
                    "not_before": row.get("not_before"),
                    "not_after": row.get("not_after"),
                    "logged_at": row.get("entry_timestamp"),
                    "names": sorted(set(cert_names))[:60],
                })
        ordered = sorted(names)
        issuers: dict[str, int] = {}
        for certificate in certificates:
            if certificate.get("issuer"):
                issuers[certificate["issuer"]] = issuers.get(certificate["issuer"], 0) + 1
        now = datetime.now(timezone.utc)
        date_windows = []
        for certificate in certificates:
            try:
                start = datetime.fromisoformat(str(certificate.get("not_before", "")).replace("Z", "+00:00"))
                end = datetime.fromisoformat(str(certificate.get("not_after", "")).replace("Z", "+00:00"))
                if start.tzinfo is None:
                    start = start.replace(tzinfo=timezone.utc)
                if end.tzinfo is None:
                    end = end.replace(tzinfo=timezone.utc)
                date_windows.append((start, end))
            except (TypeError, ValueError):
                continue
        ct_summary = {
            "sampled_certificates": len(certificates),
            "wildcard_entries_seen": wildcard_count,
            "within_validity_window_now": sum(1 for start, end in date_windows if start <= now <= end),
            "expired_by_not_after": sum(1 for _, end in date_windows if end < now),
            "expires_within_30_days": sum(1 for _, end in date_windows if now < end <= now + timedelta(days=30)),
            "earliest_not_after": min((end for _, end in date_windows), default=None).isoformat() if date_windows else None,
            "latest_not_after": max((end for _, end in date_windows), default=None).isoformat() if date_windows else None,
            "scope_note": "CT kayıtları sertifika ilanlarını gösterir; sitenin şu anda hangi sertifikayı sunduğunu veya iptal durumunu doğrulamaz.",
        }
        return {
            "available": True,
            "count": len(ordered),
            "names": ordered[:750],
            "truncated": len(ordered) > 750,
            "certificates": certificates,
            "issuer_counts": sorted(issuers.items(), key=lambda item: (-item[1], item[0]))[:30],
            "summary": ct_summary,
        }
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"available": False, "names": [], "message": "Sertifika şeffaflığı kaynağına şu anda ulaşılamıyor."}


def analyze_spf(records: list[str]) -> list[dict]:
    dns_lookup_mechanisms = {"a", "mx", "ptr", "exists", "include"}
    analyses = []
    for record in records:
        lookups = []
        includes = []
        ip_ranges = []
        redirect = None
        all_qualifier = None
        for token in record.split()[1:]:
            if token.lower().startswith("redirect="):
                redirect = token.split("=", 1)[1]
                lookups.append("redirect")
                continue
            if "=" in token:
                continue
            term = token[1:] if token[:1] in {"+", "-", "~", "?"} else token
            lower_term = term.lower()
            if lower_term.startswith(("ip4:", "ip6:")):
                ip_ranges.append(term)
                continue
            mechanism = re.split(r"[:/]", term, 1)[0].lower()
            if mechanism == "all":
                all_qualifier = (token[0] if token[:1] in {"+", "-", "~", "?"} else "+") + "all"
            if mechanism in dns_lookup_mechanisms:
                lookups.append(mechanism)
                if mechanism == "include" and ":" in term:
                    includes.append(term.split(":", 1)[1].split("/", 1)[0])
        analyses.append({
            "record": record,
            "declared_dns_lookup_terms": lookups,
            "declared_dns_lookup_count": len(lookups),
            "over_ten_term_limit_in_this_record": len(lookups) > 10,
            "include_targets": includes,
            "ip_mechanisms": ip_ranges[:40],
            "redirect_target": redirect,
            "all_qualifier": all_qualifier,
            "scope_note": "Bu sayım yalnızca görünen SPF kaydındaki terimleri sayar; include/redirect hedeflerini çözümleyip toplamaz.",
        })
    return analyses


def parse_dmarc_tags(records: list[str]) -> dict[str, str]:
    if not records:
        return {}
    tags: dict[str, str] = {}
    for item in records[0].split(";"):
        key, separator, value = item.strip().partition("=")
        if separator and key.strip():
            tags[key.strip().lower()] = value.strip()
    return tags


def wayback_lookup(domain: str) -> dict:
    captured: dict[tuple[str, str], dict] = {}
    successful_queries = 0
    params = urllib.parse.urlencode({
        "url": f"*.{domain}/*",
        "output": "json",
        "fl": "timestamp,original,statuscode,mimetype",
        "filter": "statuscode:200",
        "limit": "2000",
    })
    try:
        rows = http_json(f"https://web.archive.org/cdx/search/cdx?{params}", timeout=15, max_bytes=3_000_000)
        successful_queries = 1
        if isinstance(rows, list) and len(rows) >= 2:
            header = [str(item) for item in rows[0]]
            for values in rows[1:]:
                if not isinstance(values, list) or len(values) != len(header):
                    continue
                entry = dict(zip(header, values))
                url = entry.get("original")
                timestamp = entry.get("timestamp")
                if url and timestamp:
                    captured[(timestamp, url)] = {
                        "timestamp": timestamp,
                        "url": url,
                        "status": entry.get("statuscode"),
                        "mime_type": entry.get("mimetype"),
                    }
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        pass
    records = sorted(captured.values(), key=lambda item: item["timestamp"])
    mime_counts: dict[str, int] = {}
    for item in records:
        mt = item.get("mime_type") or "unknown"
        mime_counts[mt] = mime_counts.get(mt, 0) + 1
    return {
        "available": successful_queries > 0,
        "message": None if successful_queries else "Internet Archive CDX kaynağına şu anda ulaşılamıyor.",
        "count": len(records),
        "first_seen": records[0]["timestamp"] if records else None,
        "last_seen": records[-1]["timestamp"] if records else None,
        "mime_summary": sorted(mime_counts.items(), key=lambda x: (-x[1], x[0]))[:20],
        "records": records[:350],
        "truncated": len(records) > 350,
    }


def virustotal_lookup(kind: str, indicator: str, api_key: str) -> dict:
    endpoint = "domains" if kind == "domain" else "ip_addresses"
    encoded = urllib.parse.quote(indicator, safe=":" if kind == "ip" else ".-")
    try:
        response = http_json(
            f"https://www.virustotal.com/api/v3/{endpoint}/{encoded}",
            headers={"x-apikey": api_key, "Accept": "application/json"},
            timeout=15,
        )
        attributes = response.get("data", {}).get("attributes", {})
        stats = attributes.get("last_analysis_stats", {})
        if not attributes:
            return {"status": "unavailable", "message": "VirusTotal bu hedef için rapor döndürmedi."}
        passive_dns = []
        try:
            relationship_url = urllib.parse.urlencode({"limit": "60"})
            relationship_response = http_json(
                f"https://www.virustotal.com/api/v3/{endpoint}/{encoded}/resolutions?{relationship_url}",
                headers={"x-apikey": api_key, "Accept": "application/json"},
                timeout=12,
            )
            for item in relationship_response.get("data", [])[:60]:
                resolution = item.get("attributes", {})
                passive_dns.append({
                    "date": resolution.get("date"),
                    "host_name": resolution.get("host_name"),
                    "ip_address": resolution.get("ip_address"),
                    "resolver": resolution.get("resolver"),
                })
        except (urllib.error.URLError, TimeoutError, ValueError, OSError):
            pass
        selected = {
            "status": "ok",
            "reputation": attributes.get("reputation"),
            "last_analysis_stats": stats,
            "last_analysis_date": attributes.get("last_analysis_date"),
            "last_modification_date": attributes.get("last_modification_date"),
            "tags": attributes.get("tags", [])[:40],
            "categories": attributes.get("categories", {}),
            "as_owner": attributes.get("as_owner"),
            "asn": attributes.get("asn"),
            "country": attributes.get("country"),
            "network": attributes.get("network"),
            "regional_internet_registry": attributes.get("regional_internet_registry"),
            "total_votes": attributes.get("total_votes", {}),
            "passive_dns": passive_dns,
        }
        if kind == "domain":
            selected["creation_date"] = attributes.get("creation_date")
            selected["registrar"] = attributes.get("registrar")
            selected["last_dns_records_date"] = attributes.get("last_dns_records_date")
            selected["last_dns_records"] = [
                {key: record.get(key) for key in ("type", "value", "ttl", "priority") if record.get(key) is not None}
                for record in attributes.get("last_dns_records", [])[:150]
            ]
        return selected
    except urllib.error.HTTPError as exc:
        messages = {
            401: "VirusTotal API anahtarı kabul edilmedi.",
            403: "VirusTotal bu API planı için isteği reddetti.",
            404: "VirusTotal bu hedef için rapor bulamadı.",
            429: "VirusTotal sorgu sınırına ulaşıldı.",
        }
        return {"status": "error", "message": messages.get(exc.code, f"VirusTotal yanıt vermedi (HTTP {exc.code}).")}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": "error", "message": "VirusTotal kaynağına şu anda ulaşılamıyor."}


def abuseipdb_lookup(ip_address: str, api_key: str) -> dict:
    params = urllib.parse.urlencode({"ipAddress": ip_address, "maxAgeInDays": "90"})
    try:
        response = http_json(
            f"https://api.abuseipdb.com/api/v2/check?{params}",
            headers={"Key": api_key, "Accept": "application/json"},
            timeout=12,
        )
        data = response.get("data", {})
        return {
            "status": "ok",
            "ip_address": data.get("ipAddress"),
            "is_whitelisted": data.get("isWhitelisted"),
            "abuse_confidence_score": data.get("abuseConfidenceScore"),
            "country_code": data.get("countryCode"),
            "usage_type": data.get("usageType"),
            "isp": data.get("isp"),
            "domain": data.get("domain"),
            "hostnames": data.get("hostnames", [])[:40],
            "total_reports": data.get("totalReports"),
            "distinct_reporters": data.get("numDistinctUsers"),
            "last_reported_at": data.get("lastReportedAt"),
        }
    except urllib.error.HTTPError as exc:
        messages = {
            401: "AbuseIPDB API anahtarı kabul edilmedi.",
            429: "AbuseIPDB sorgu sınırına ulaşıldı.",
        }
        return {"status": "error", "message": messages.get(exc.code, f"AbuseIPDB yanıt vermedi (HTTP {exc.code}).")}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": "error", "message": "AbuseIPDB kaynağına şu anda ulaşılamıyor."}


def otx_lookup(kind: str, indicator: str, api_key: str) -> dict:
    if kind == "domain":
        indicator_type = "domain"
    else:
        indicator_type = "IPv6" if ipaddress.ip_address(indicator).version == 6 else "IPv4"
    encoded = urllib.parse.quote(indicator, safe=".-")

    def section(name: str) -> dict:
        try:
            return http_json(
                f"https://otx.alienvault.com/api/v1/indicators/{indicator_type}/{encoded}/{name}",
                headers={"X-OTX-API-KEY": api_key, "Accept": "application/json"},
                timeout=15,
            )
        except (urllib.error.URLError, TimeoutError, ValueError, OSError):
            return {}

    with ThreadPoolExecutor(max_workers=2) as pool:
        general_future = pool.submit(section, "general")
        passive_future = pool.submit(section, "passive_dns")
        general = general_future.result()
        passive = passive_future.result()
    if not general:
        return {"status": "error", "message": "OTX yanıt vermedi veya API anahtarı kabul edilmedi."}
    pulse_info = general.get("pulse_info", {})
    pulses = []
    for pulse in pulse_info.get("pulses", [])[:40]:
        pulses.append({
            "name": pulse.get("name"),
            "description": pulse.get("description"),
            "created": pulse.get("created"),
            "modified": pulse.get("modified"),
            "tags": pulse.get("tags", [])[:30],
            "adversary": pulse.get("adversary"),
            "malware_families": pulse.get("malware_families", [])[:30],
            "attack_ids": pulse.get("attack_ids", [])[:30],
            "tlp": pulse.get("TLP"),
        })
    passive_dns = []
    for item in passive.get("passive_dns", [])[:150]:
        passive_dns.append({
            "hostname": item.get("hostname"),
            "address": item.get("address"),
            "record_type": item.get("record_type"),
            "first": item.get("first"),
            "last": item.get("last"),
            "asn": item.get("asn"),
        })
    return {
        "status": "ok",
        "pulse_count": pulse_info.get("count", len(pulses)),
        "pulses": pulses,
        "passive_dns": passive_dns,
        "reputation": general.get("reputation"),
    }


def threatfox_lookup(indicator: str, api_key: str) -> dict:
    form = urllib.parse.urlencode({"query": "search_ioc", "search_term": indicator, "exact_match": "true"}).encode("utf-8")
    request = urllib.request.Request(
        "https://threatfox-api.abuse.ch/api/v1/",
        data=form,
        headers={"Auth-Key": api_key, "Accept": "application/json", "Content-Type": "application/x-www-form-urlencoded", "User-Agent": USER_AGENT},
        method="POST",
    )
    try:
        with urllib.request.urlopen(request, timeout=15) as response:
            body = response.read(2_000_001)
        if len(body) > 2_000_000:
            return {"status": "error", "message": "ThreatFox yanıt boyutu sınırı aşıldı."}
        result = json.loads(body.decode("utf-8"))
        query_status = result.get("query_status")
        if query_status == "no_result":
            return {"status": "ok", "count": 0, "iocs": []}
        if query_status != "ok":
            return {"status": "error", "message": f"ThreatFox sorgu durumu: {query_status or 'bilinmiyor'}"}
        iocs = []
        for item in (result.get("data") or [])[:80]:
            iocs.append({
                "ioc": item.get("ioc"),
                "ioc_type": item.get("ioc_type"),
                "threat_type": item.get("threat_type_desc") or item.get("threat_type"),
                "malware": item.get("malware_printable") or item.get("malware"),
                "confidence": item.get("confidence_level"),
                "first_seen": item.get("first_seen"),
                "last_seen": item.get("last_seen"),
                "reporter": item.get("reporter"),
                "reference": item.get("reference"),
                "tags": item.get("tags", [])[:30],
            })
        return {"status": "ok", "count": len(iocs), "iocs": iocs}
    except urllib.error.HTTPError as exc:
        return {"status": "error", "message": f"ThreatFox yanıt vermedi (HTTP {exc.code})."}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": "error", "message": "ThreatFox kaynağına şu anda ulaşılamıyor."}


def shodan_internetdb_lookup(ip_text: str) -> dict:
    try:
        data = http_json(f"https://internetdb.shodan.io/{urllib.parse.quote(ip_text, safe=':')}", timeout=12)
        if not isinstance(data, dict):
            return {"status": "error", "message": "Shodan InternetDB beklenmeyen bir yanıt verdi."}

        def values(name: str, limit: int) -> list[str]:
            raw = data.get(name)
            return [item for item in raw if isinstance(item, str)][:limit] if isinstance(raw, list) else []

        raw_ports = data.get("ports")
        return {
            "status": "ok",
            "found": bool(data.get("ip")),
            "ports": sorted({port for port in raw_ports if isinstance(port, int) and 0 < port < 65536}) if isinstance(raw_ports, list) else [],
            "hostnames": values("hostnames", 80),
            "cpes": values("cpes", 80),
            "tags": values("tags", 80),
            "vulnerabilities": values("vulns", 150),
        }
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            return {"status": "ok", "found": False, "ports": [], "hostnames": [], "cpes": [], "tags": [], "vulnerabilities": []}
        if exc.code == 429:
            return {"status": "error", "message": "Shodan InternetDB sorgu sınırına ulaşıldı."}
        return {"status": "error", "message": f"Shodan InternetDB yanıt vermedi (HTTP {exc.code})."}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": "error", "message": "Shodan InternetDB kaynağına şu anda ulaşılamıyor."}


def urlscan_search(kind: str, indicator: str, api_key: str = "") -> dict:
    field = "domain" if kind == "domain" else "ip"
    query = urllib.parse.urlencode({"q": f"{field}:{indicator}", "size": "100", "datasource": "scans"})
    try:
        headers = {"api-key": api_key} if api_key else None
        data = http_json(f"https://urlscan.io/api/v1/search?{query}", headers=headers, timeout=15, max_bytes=4_500_000)
        if not isinstance(data, dict):
            return {"status": "error", "message": "urlscan.io beklenmeyen bir yanıt verdi."}
        scans = []
        raw_results = data.get("results")
        for item in (raw_results[:80] if isinstance(raw_results, list) else []):
            if not isinstance(item, dict):
                continue
            task = item.get("task") if isinstance(item.get("task"), dict) else {}
            page = item.get("page") if isinstance(item.get("page"), dict) else {}
            verdicts = item.get("verdicts") if isinstance(item.get("verdicts"), dict) else {}
            page_url = page.get("url")
            if isinstance(page_url, str):
                try:
                    parsed_url = urllib.parse.urlsplit(page_url)
                    safe_netloc = parsed_url.netloc.rsplit("@", 1)[-1]
                    page_url = urllib.parse.urlunsplit((parsed_url.scheme, safe_netloc, parsed_url.path, "", ""))
                except ValueError:
                    page_url = None
            scans.append({
                "uuid": task.get("uuid") or item.get("_id"),
                "time": task.get("time"),
                "visibility": task.get("visibility"),
                "url": page_url,
                "domain": page.get("domain") or task.get("domain"),
                "title": page.get("title"),
                "ip": page.get("ip"),
                "asn": page.get("asn"),
                "asn_name": page.get("asnname"),
                "country": page.get("country"),
                "http_status": page.get("status"),
                "malicious": verdicts.get("malicious"),
                "score": verdicts.get("score"),
                "categories": verdicts.get("categories", [])[:25] if isinstance(verdicts.get("categories"), list) else [],
            })
        return {
            "status": "ok",
            "total": data.get("total", len(scans)),
            "authenticated": bool(api_key),
            "search_date_limit_days": data.get("search_date_limit_days"),
            "scans": scans,
        }
    except urllib.error.HTTPError as exc:
        messages = {
            401: "urlscan.io API anahtarı kabul edilmedi.",
            403: "urlscan.io erişimi reddetti; anahtar kapsamını/planını kontrol et.",
            429: "urlscan.io sorgu sınırına ulaşıldı.",
        }
        return {"status": "error", "message": messages.get(exc.code, f"urlscan.io yanıt vermedi (HTTP {exc.code}).")}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": "error", "message": "urlscan.io kaynağına şu anda ulaşılamıyor."}


def cloudflare_edge_lookup(raw_dns: list[dict]) -> dict:
    nameservers = raw_dns[3].get("values", []) if len(raw_dns) > 3 and isinstance(raw_dns[3], dict) else []
    if not isinstance(nameservers, list):
        nameservers = []
    cloudflare_ns = [name for name in nameservers if isinstance(name, str) and name.rstrip(".").lower().endswith(".ns.cloudflare.com")]
    addresses = []
    for index in (4, 5):
        values = raw_dns[index].get("values", []) if len(raw_dns) > index else []
        for value in values:
            try:
                address = ipaddress.ip_address(value)
                if address.is_global:
                    addresses.append(address.compressed)
            except (ValueError, TypeError):
                continue
    addresses = sorted(set(addresses))
    if not addresses:
        return {"status": "ok", "range_source_queried": False, "cloudflare_nameservers": cloudflare_ns, "records": [], "cloudflare_range_matches": []}
    try:
        data = http_json("https://api.cloudflare.com/client/v4/ips", timeout=10)
        if not isinstance(data, dict) or data.get("success") is False or not isinstance(data.get("result"), dict):
            raise ValueError("Cloudflare range response was invalid")
        result = data["result"]
        ranges = []
        for key in ("ipv4_cidrs", "ipv6_cidrs"):
            entries = result.get(key, []) if isinstance(result, dict) else []
            for cidr in (entries if isinstance(entries, list) else []):
                try:
                    ranges.append(ipaddress.ip_network(cidr, strict=False))
                except (ValueError, TypeError):
                    continue
        records = []
        matches = []
        for address_text in addresses[:40]:
            address = ipaddress.ip_address(address_text)
            matched = any(address.version == network.version and address in network for network in ranges)
            records.append({"ip": address_text, "cloudflare_range_match": matched})
            if matched:
                matches.append(address_text)
        return {"status": "ok", "range_source_queried": True, "cloudflare_nameservers": cloudflare_ns, "records": records, "cloudflare_range_matches": matches}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": "unavailable", "range_source_queried": True, "cloudflare_nameservers": cloudflare_ns, "records": [], "cloudflare_range_matches": [], "message": "Cloudflare IP aralık listesi alınamadı."}


def rdap_lookup(domain: str) -> dict:
    try:
        data = http_json(f"https://rdap.org/domain/{urllib.parse.quote(domain, safe='.-')}", timeout=10)
        events = {}
        for event in data.get("events", []):
            action = event.get("eventAction", "")
            if action in {"registration", "expiration", "last changed"}:
                events[action] = event.get("eventDate")
        registrar = None
        roles_seen: set[str] = set()
        for entity in data.get("entities", []):
            roles = entity.get("roles", [])
            for r in roles:
                if isinstance(r, str):
                    roles_seen.add(r)
            if "registrar" in roles:
                vcard = entity.get("vcardArray", [])
                if len(vcard) > 1:
                    for row in vcard[1]:
                        if row and row[0] == "fn" and len(row) > 3:
                            registrar = row[3]
                            break
        nameservers = [entry.get("ldhName", "").lower() for entry in data.get("nameservers", []) if entry.get("ldhName")]
        return {
            "available": True,
            "registrar": registrar,
            "roles": sorted(roles_seen),
            "events": events,
            "nameservers": nameservers,
            "status": data.get("status", []),
            "dnssec_signed": data.get("secureDNS", {}).get("delegationSigned"),
        }
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            return {"available": False, "message": "RDAP kaydı bulunamadı."}
        return {"available": False, "message": f"RDAP kaynağı yanıt vermedi (HTTP {exc.code})."}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"available": False, "message": "RDAP kaynağına şu anda ulaşılamıyor."}


def breach_lookup(email: str, api_key: str) -> dict:
    url = "https://haveibeenpwned.com/api/v3/breachedaccount/" + urllib.parse.quote(email, safe="")
    url += "?truncateResponse=false"
    try:
        result = http_json(url, headers={"hibp-api-key": api_key, "User-Agent": USER_AGENT}, timeout=12)
        if not isinstance(result, list):
            return {"status": "error", "message": "HIBP beklenmeyen bir yanıt verdi."}
        breaches = []
        for item in result:
            breaches.append({
                "name": item.get("Name", "Bilinmeyen ihlal"),
                "title": item.get("Title", item.get("Name", "Bilinmeyen ihlal")),
                "domain": item.get("Domain", ""),
                "date": item.get("BreachDate", ""),
                "added_date": item.get("AddedDate", ""),
                "data_classes": item.get("DataClasses", []),
                "verified": item.get("IsVerified", False),
            })
        return {"status": "ok", "breaches": breaches}
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            return {"status": "ok", "breaches": []}
        messages = {
            401: "API anahtarı kabul edilmedi.",
            403: "HIBP isteği reddetti. Anahtarın ve planının bu sorguyu desteklediğini kontrol et.",
            429: "HIBP sorgu sınırına ulaşıldı. Biraz sonra tekrar dene.",
        }
        return {"status": "error", "message": messages.get(exc.code, f"HIBP yanıt vermedi (HTTP {exc.code}).")}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"status": "error", "message": "HIBP kaynağına şu anda ulaşılamıyor."}


def domain_report(domain: str, *, mode: str = "domain", email: str | None = None, email_local: str | None = None, payload: dict | None = None) -> dict:
    base_queries = [
        (domain, "MX"),
        (domain, "TXT"),
        (f"_dmarc.{domain}", "TXT"),
        (domain, "NS"),
        (domain, "A"),
        (domain, "AAAA"),
        (domain, "CAA"),
        (domain, "SOA"),
        (domain, "DNSKEY"),
        (domain, "DS"),
        (domain, "CNAME"),
        (domain, "HTTPS"),
        (f"_mta-sts.{domain}", "TXT"),
        (f"_smtp._tls.{domain}", "TXT"),
        (f"default._bimi.{domain}", "TXT"),
        (domain, "PTR"),
        (domain, "LOC"),
        (domain, "HINFO"),
        (domain, "RP"),
        (domain, "NAPTR"),
    ]
    dkim_selectors = [
        "default", "selector1", "selector2", "google", "s1", "s2", "mail",
        "k1", "k2", "k3", "amazonses", "zoho", "protonmail", "protonmail2", "protonmail3",
        "sendgrid", "yandex", "mx", "dkim", "smtp", "mandrill", "mailgun", "postmark",
        "cm", "everlytick", "turbo-smtp", "mailjet", "sparkpost", "brevo", "klaviyo",
    ]
    srv_targets = [
        f"_autodiscover._tcp.{domain}",
        f"_caldav._tcp.{domain}",
        f"_carddav._tcp.{domain}",
        f"_sip._tls.{domain}",
        f"_xmpp-client._tcp.{domain}",
        f"_imaps._tcp.{domain}",
        f"_submission._tcp.{domain}",
        f"_pop3s._tcp.{domain}",
        f"_ldap._tcp.{domain}",
        f"_kerberos._tcp.{domain}",
    ]
    names = list(base_queries)
    names.extend((f"{selector}._domainkey.{domain}", "TXT") for selector in dkim_selectors)
    names.extend((srv_name, "SRV") for srv_name in srv_targets)

    payload = payload or {}
    vt_key = payload.get("virustotal_api_key")
    domain_intel_mode = mode in {"domain", "email"}
    vt_enabled = domain_intel_mode and payload.get("check_virustotal") is True and payload.get("virustotal_consent") is True and isinstance(vt_key, str) and bool(vt_key.strip())
    otx_key = payload.get("otx_api_key")
    otx_enabled = domain_intel_mode and payload.get("check_otx") is True and payload.get("otx_consent") is True and isinstance(otx_key, str) and bool(otx_key.strip())
    threatfox_key = payload.get("threatfox_api_key")
    threatfox_enabled = domain_intel_mode and payload.get("check_threatfox") is True and payload.get("threatfox_consent") is True and isinstance(threatfox_key, str) and bool(threatfox_key.strip())
    urlscan_key = payload.get("urlscan_api_key")
    urlscan_enabled = domain_intel_mode and payload.get("check_urlscan") is True and payload.get("urlscan_consent") is True

    with ThreadPoolExecutor(max_workers=48) as pool:
        dns_futures = [pool.submit(dns_query, name, kind) for name, kind in names]
        rdap_future = pool.submit(rdap_lookup, domain)
        ct_future = pool.submit(certificate_transparency_lookup, domain)
        ht_future = pool.submit(hackertarget_host_lookup, domain)
        archive_future = pool.submit(wayback_lookup, domain)
        vt_future = pool.submit(virustotal_lookup, "domain", domain, vt_key.strip()) if vt_enabled else None
        otx_future = pool.submit(otx_lookup, "domain", domain, otx_key.strip()) if otx_enabled else None
        threatfox_future = pool.submit(threatfox_lookup, domain, threatfox_key.strip()) if threatfox_enabled else None
        urlscan_future = pool.submit(urlscan_search, "domain", domain, urlscan_key.strip() if isinstance(urlscan_key, str) else "") if urlscan_enabled else None
        raw_dns = [future.result() for future in dns_futures]

        mx_hosts = []
        for answer in raw_dns[0].get("values", []):
            fields = answer.split()
            host = fields[-1].rstrip(".").lower() if fields else ""
            if host and host not in mx_hosts:
                mx_hosts.append(host)
        mx_hosts = mx_hosts[:6]
        tlsa_futures = {
            host: pool.submit(dns_query, f"_25._tcp.{host}", "TLSA")
            for host in mx_hosts
        }
        cloudflare_future = pool.submit(cloudflare_edge_lookup, raw_dns) if mode == "domain" else None
        rdap = rdap_future.result()
        certificates = ct_future.result()
        ht_entries = ht_future.result()
        archive = archive_future.result()
        vt_result = vt_future.result() if vt_future else {"status": "skipped", "message": "İsteğe bağlı VirusTotal sorgusu seçilmedi."}
        otx_result = otx_future.result() if otx_future else {"status": "skipped", "message": "İsteğe bağlı OTX sorgusu seçilmedi."}
        threatfox_result = threatfox_future.result() if threatfox_future else {"status": "skipped", "message": "İsteğe bağlı ThreatFox sorgusu seçilmedi."}
        urlscan_result = urlscan_future.result() if urlscan_future else {"status": "skipped", "message": "İsteğe bağlı urlscan.io araması seçilmedi."}
        mail_dane = []
        for host, future in tlsa_futures.items():
            tlsa_result = future.result()
            mail_dane.append({
                "mx_host": host,
                "records": tlsa_result.get("values", []),
                "dnssec_authenticated": tlsa_result.get("dnssec_authenticated"),
            })
        cloudflare_result = cloudflare_future.result() if cloudflare_future else {"status": "skipped", "message": "Alan adı modunda gösterilir."}

    ht_names = [item["host"] for item in ht_entries]
    combined_subdomains = sorted(set(certificates.get("names", []) + ht_names))[:750]
    certificates["combined_names"] = combined_subdomains
    certificates["combined_count"] = len(combined_subdomains)
    certificates["hackertarget_count"] = len(ht_names)
    certificates["hackertarget_entries"] = ht_entries[:160]

    mx_values = raw_dns[0]["values"]
    mx = []
    for value in mx_values:
        fields = value.split()
        if len(fields) >= 2:
            try:
                priority = int(fields[0])
            except ValueError:
                priority = None
            mx.append({"priority": priority, "host": fields[-1].rstrip(".")})
        else:
            mx.append({"priority": None, "host": value.rstrip(".")})

    txt_records = raw_dns[1]["values"]
    spf = [record for record in txt_records if record.lower().startswith("v=spf1")]
    dmarc_records = [record for record in raw_dns[2]["values"] if record.lower().startswith("v=dmarc1")]
    spf_analysis = analyze_spf(spf)
    dmarc_tags = parse_dmarc_tags(dmarc_records)
    dmarc_policy = None
    if dmarc_records:
        match = re.search(r"(?:^|;)\s*p\s*=\s*([^;\s]+)", dmarc_records[0], re.IGNORECASE)
        dmarc_policy = match.group(1).lower() if match else None

    dkim_offset = len(base_queries)
    found_dkim = [
        {"selector": selector, "records": raw_dns[dkim_offset + index]["values"]}
        for index, selector in enumerate(dkim_selectors)
        if raw_dns[dkim_offset + index]["values"]
    ]
    srv_offset = dkim_offset + len(dkim_selectors)
    found_srv = [
        {"service": srv_targets[index], "records": raw_dns[srv_offset + index]["values"]}
        for index in range(len(srv_targets))
        if raw_dns[srv_offset + index]["values"]
    ]
    with DNS_CACHE_LOCK:
        dns_cache_entries = len(DNS_CACHE)
    dns_cache_hits = sum(1 for entry in raw_dns if entry.get("cache_hit"))

    result = {
        "mode": mode,
        "domain": domain,
        "checked_at": datetime.now(timezone.utc).isoformat(),
        "dns": {
            "mx": mx,
            "txt": txt_records,
            "spf": spf,
            "spf_analysis": spf_analysis,
            "dmarc": dmarc_records,
            "dmarc_policy": dmarc_policy,
            "dmarc_tags": dmarc_tags,
            "nameservers": raw_dns[3]["values"],
            "a": raw_dns[4]["values"],
            "aaaa": raw_dns[5]["values"],
            "caa": raw_dns[6]["values"],
            "soa": raw_dns[7]["values"],
            "dnskey": raw_dns[8]["values"],
            "ds": raw_dns[9]["values"],
            "cname": raw_dns[10]["values"],
            "https": raw_dns[11]["values"],
            "mta_sts": raw_dns[12]["values"],
            "tls_rpt": raw_dns[13]["values"],
            "bimi": raw_dns[14]["values"],
            "ptr": raw_dns[15]["values"],
            "loc": raw_dns[16]["values"],
            "hinfo": raw_dns[17]["values"],
            "rp": raw_dns[18]["values"],
            "naptr": raw_dns[19]["values"],
            "dkim_common_selectors": found_dkim,
            "srv_records": found_srv,
            "mail_dane_tlsa": mail_dane,
            "dnssec_authenticated_answers": sum(1 for entry in raw_dns if entry.get("dnssec_authenticated") is True),
            "dnssec_checked_answers": sum(1 for entry in raw_dns if entry.get("dnssec_authenticated") is not None),
            "cache": {"hits": dns_cache_hits, "queries": len(raw_dns), "entries": dns_cache_entries},
            "errors": [entry["error"] for entry in raw_dns if entry.get("error")],
        },
        "rdap": rdap,
        "certificate_transparency": certificates,
        "wayback": archive,
        "threat_intel": {"virustotal": vt_result, "otx": otx_result, "threatfox": threatfox_result},
        "historical_intel": {"urlscan": urlscan_result},
        "edge_assessment": cloudflare_result,
        "sources": ["Cloudflare DNS-over-HTTPS", "RDAP", "crt.sh Certificate Transparency", "HackerTarget Host Search", "Internet Archive CDX"],
    }
    if mode == "domain" and cloudflare_result.get("range_source_queried"):
        result["sources"].append("Cloudflare published IP ranges")
    if vt_enabled:
        result["sources"].append("VirusTotal")
    if otx_enabled:
        result["sources"].append("AlienVault OTX")
    if threatfox_enabled:
        result["sources"].append("ThreatFox")
    if urlscan_enabled:
        result["sources"].append("urlscan.io historical search")
    if email:
        result["email"] = email
        result["email_local_analysis"] = analyze_email_local_part(email_local or email.split("@", 1)[0], domain)
        result["breach_check"] = {"status": "skipped", "message": "Bu sorgu seçilmedi."}
    key = payload.get("hibp_api_key")
    if email and payload.get("check_breaches") is True and isinstance(key, str) and key.strip():
        result["breach_check"] = breach_lookup(email, key.strip())
        result["sources"].append("Have I Been Pwned")
    return result


def ripestat_data(endpoint: str, params: dict[str, str], *, timeout: int = 12) -> dict:
    query = urllib.parse.urlencode(params)
    try:
        result = http_json(f"https://stat.ripe.net/data/{endpoint}/data.json?{query}", timeout=timeout)
        if result.get("status") == "ok" and isinstance(result.get("data"), dict):
            return result["data"]
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        pass
    return {}


def rdap_ip_lookup(address: ipaddress.IPv4Address | ipaddress.IPv6Address) -> dict:
    encoded = urllib.parse.quote(address.compressed, safe=":")
    try:
        data = http_json(f"https://rdap.org/ip/{encoded}", timeout=12)
        events = {}
        for event in data.get("events", []):
            action = event.get("eventAction", "")
            if action in {"registration", "last changed"}:
                events[action] = event.get("eventDate")
        organizations = []
        for entity in data.get("entities", []):
            roles = entity.get("roles", [])
            if any(role in roles for role in ("registrant", "administrative", "technical")):
                vcard = entity.get("vcardArray", [])
                if len(vcard) > 1:
                    for row in vcard[1]:
                        if row and row[0] == "fn" and len(row) > 3 and isinstance(row[3], str):
                            organizations.append(row[3])
                            break
        return {
            "available": True,
            "name": data.get("name"),
            "handle": data.get("handle"),
            "type": data.get("type"),
            "country": data.get("country"),
            "start_address": data.get("startAddress"),
            "end_address": data.get("endAddress"),
            "status": data.get("status", []),
            "events": events,
            "organizations": sorted(set(organizations)),
        }
    except urllib.error.HTTPError as exc:
        return {"available": False, "message": f"IP RDAP kaydı bulunamadı veya erişilemedi (HTTP {exc.code})."}
    except (urllib.error.URLError, TimeoutError, ValueError, OSError):
        return {"available": False, "message": "IP RDAP kaynağına şu anda ulaşılamıyor."}


def summarize_looking_glass(data: dict) -> dict:
    raw_collectors = data.get("rrcs", [])
    collectors = raw_collectors if isinstance(raw_collectors, list) else []
    routes = []
    total_routes = 0
    unique_paths = set()
    for collector in collectors:
        if not isinstance(collector, dict):
            continue
        peers = collector.get("peers", [])
        peers = peers if isinstance(peers, list) else []
        total_routes += len(peers)
        for peer in peers:
            if not isinstance(peer, dict):
                continue
            raw_path = peer.get("as_path", [])
            if isinstance(raw_path, str):
                path = [part.removeprefix("AS") for part in raw_path.split()]
            elif isinstance(raw_path, list):
                path = [str(part).removeprefix("AS") for part in raw_path]
            else:
                path = []
            if path:
                unique_paths.add(" ".join(path))
            routes.append({
                "collector": collector.get("rrc"),
                "location": collector.get("location"),
                "prefix": peer.get("prefix"),
                "origin_asn": peer.get("asn_origin") or peer.get("asn_orgin"),
                "origin_type": peer.get("origin"),
                "as_path": path,
                "last_updated": peer.get("last_updated"),
                "last_seen": peer.get("latest_time") or peer.get("lastest_time"),
                "communities": peer.get("community", [])[:30] if isinstance(peer.get("community"), list) else [],
                "large_communities": peer.get("largeCommunity", [])[:30] if isinstance(peer.get("largeCommunity"), list) else [],
                "extended_communities": peer.get("extendedCommunity", [])[:30] if isinstance(peer.get("extendedCommunity"), list) else [],
                "community_info": peer.get("community_info", [])[:30] if isinstance(peer.get("community_info"), list) else [],
            })
    return {
        "available": bool(routes),
        "collector_count": len(collectors),
        "observed_route_count": total_routes,
        "unique_as_paths": len(unique_paths),
        "latest_time": data.get("latest_time"),
        "routes": routes[:80],
        "truncated": len(routes) > 80,
        "message": None if routes else "RIPE RIS gözlem penceresinde rota örneği bulunamadı.",
    }


def ip_report(value: object, payload: dict | None = None) -> dict:
    address = parse_ip(value)
    ip_text = address.compressed
    payload = payload or {}
    vt_key = payload.get("virustotal_api_key")
    abuse_key = payload.get("abuseipdb_api_key")
    vt_enabled = payload.get("check_virustotal") is True and payload.get("virustotal_consent") is True and isinstance(vt_key, str) and bool(vt_key.strip())
    abuse_enabled = payload.get("check_abuseipdb") is True and payload.get("abuseipdb_consent") is True and isinstance(abuse_key, str) and bool(abuse_key.strip())
    otx_key = payload.get("otx_api_key")
    otx_enabled = payload.get("check_otx") is True and payload.get("otx_consent") is True and isinstance(otx_key, str) and bool(otx_key.strip())
    threatfox_key = payload.get("threatfox_api_key")
    threatfox_enabled = payload.get("check_threatfox") is True and payload.get("threatfox_consent") is True and isinstance(threatfox_key, str) and bool(threatfox_key.strip())
    urlscan_key = payload.get("urlscan_api_key")
    urlscan_enabled = payload.get("check_urlscan") is True and payload.get("urlscan_consent") is True
    shodan_enabled = payload.get("check_shodan_internetdb") is True and payload.get("shodan_consent") is True

    with ThreadPoolExecutor(max_workers=6) as pool:
        rdap_future = pool.submit(rdap_ip_lookup, address)
        network_future = pool.submit(ripestat_data, "network-info", {"resource": ip_text})
        reverse_future = pool.submit(ripestat_data, "reverse-dns-ip", {"resource": ip_text})
        geo_future = pool.submit(ripestat_data, "maxmind-geo-lite", {"resource": ip_text})
        abuse_future = pool.submit(ripestat_data, "abuse-contact-finder", {"resource": ip_text})
        looking_glass_future = pool.submit(ripestat_data, "looking-glass", {"resource": ip_text, "look_back_limit": "86400"}, timeout=7)
        rdap = rdap_future.result()
        network = network_future.result()
        reverse = reverse_future.result()
        geo = geo_future.result()
        abuse = abuse_future.result()
        looking_glass = summarize_looking_glass(looking_glass_future.result())

    asns = [str(asn).removeprefix("AS") for asn in network.get("asns", [])]
    prefix = network.get("prefix")
    with ThreadPoolExecutor(max_workers=max(1, min(len(asns), 4))) as pool:
        asn_futures = {asn: pool.submit(ripestat_data, "as-overview", {"resource": f"AS{asn}"}) for asn in asns[:4]}
        rpki_futures = {
            asn: pool.submit(ripestat_data, "rpki-validation", {"resource": asn, "prefix": prefix})
            for asn in asns[:4]
        } if prefix else {}
        asn_details = {asn: future.result() for asn, future in asn_futures.items()}
        rpki_details = {asn: future.result() for asn, future in rpki_futures.items()}

    with ThreadPoolExecutor(max_workers=6) as pool:
        vt_future = pool.submit(virustotal_lookup, "ip", ip_text, vt_key.strip()) if vt_enabled else None
        abuse_future = pool.submit(abuseipdb_lookup, ip_text, abuse_key.strip()) if abuse_enabled else None
        otx_future = pool.submit(otx_lookup, "ip", ip_text, otx_key.strip()) if otx_enabled else None
        threatfox_future = pool.submit(threatfox_lookup, ip_text, threatfox_key.strip()) if threatfox_enabled else None
        urlscan_future = pool.submit(urlscan_search, "ip", ip_text, urlscan_key.strip() if isinstance(urlscan_key, str) else "") if urlscan_enabled else None
        shodan_future = pool.submit(shodan_internetdb_lookup, ip_text) if shodan_enabled else None
        vt_result = vt_future.result() if vt_future else {"status": "skipped", "message": "İsteğe bağlı VirusTotal sorgusu seçilmedi."}
        abuse_result = abuse_future.result() if abuse_future else {"status": "skipped", "message": "İsteğe bağlı AbuseIPDB sorgusu seçilmedi."}
        otx_result = otx_future.result() if otx_future else {"status": "skipped", "message": "İsteğe bağlı OTX sorgusu seçilmedi."}
        threatfox_result = threatfox_future.result() if threatfox_future else {"status": "skipped", "message": "İsteğe bağlı ThreatFox sorgusu seçilmedi."}
        urlscan_result = urlscan_future.result() if urlscan_future else {"status": "skipped", "message": "İsteğe bağlı urlscan.io araması seçilmedi."}
        shodan_result = shodan_future.result() if shodan_future else {"status": "skipped", "message": "İsteğe bağlı Shodan InternetDB sorgusu seçilmedi."}

    locations = []
    for resource in geo.get("located_resources", []):
        for location in resource.get("locations", []):
            locations.append({
                "country": location.get("country"),
                "city": location.get("city"),
                "latitude": location.get("latitude"),
                "longitude": location.get("longitude"),
                "resources": location.get("resources", []),
            })
    result = {
        "mode": "ip",
        "ip": ip_text,
        "version": address.version,
        "checked_at": datetime.now(timezone.utc).isoformat(),
        "rdap": rdap,
        "route": {"prefix": prefix, "asns": asns, "asn_details": asn_details, "rpki": rpki_details, "looking_glass": looking_glass},
        "reverse_dns": {"hostname": reverse.get("result"), "error": reverse.get("error")},
        "geolocation": {"locations": locations, "latest_time": geo.get("latest_time")},
        "abuse_contacts": abuse.get("abuse_contacts", []),
        "threat_intel": {"virustotal": vt_result, "abuseipdb": abuse_result, "otx": otx_result, "threatfox": threatfox_result},
        "historical_intel": {"urlscan": urlscan_result},
        "network_exposure": {"shodan_internetdb": shodan_result},
        "sources": ["RDAP", "RIPEstat Network Info", "RIPEstat Looking Glass", "RIPEstat GeoLite", "RIPEstat Reverse DNS", "RIPEstat Abuse Contact Finder"],
    }
    if vt_enabled:
        result["sources"].append("VirusTotal")
    if abuse_enabled:
        result["sources"].append("AbuseIPDB")
    if otx_enabled:
        result["sources"].append("AlienVault OTX")
    if threatfox_enabled:
        result["sources"].append("ThreatFox")
    if urlscan_enabled:
        result["sources"].append("urlscan.io historical search")
    if shodan_enabled:
        result["sources"].append("Shodan InternetDB")
    return result


def analyze(payload: dict) -> dict:
    mode = payload.get("mode", "email")
    if mode == "phone":
        return phone_report(payload.get("target"), payload)
    if mode == "ip":
        return ip_report(payload.get("target"), payload)
    if mode == "domain":
        domain = parse_domain(payload.get("target"))
        return domain_report(domain, payload=payload)
    if mode != "email":
        raise LookupError("Analiz modu geçersiz.")
    email, local, domain = parse_email(payload.get("target", payload.get("email")))
    return domain_report(domain, mode="email", email=email, email_local=local, payload=payload)


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt: str, *args) -> None:
        if self.path.startswith("/api/analyze"):
            print("[render] OSINT analizi isteği işlendi.")
        else:
            super().log_message(fmt, *args)

    def _clean_path(self) -> str:
        path = self.path.split("?", 1)[0].strip()
        if path != "/":
            path = path.rstrip("/")
        return path or "/"

    def _client_ip(self) -> str:
        forwarded = self.headers.get("X-Forwarded-For", "")
        if forwarded:
            first_hop = forwarded.split(",", 1)[0].strip()
            if first_hop:
                return first_hop
        return self.client_address[0] if self.client_address else "unknown"

    def _send(self, status: int, body: bytes, content_type: str, head_only: bool = False) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if not head_only:
            self.wfile.write(body)

    def _handle_get(self, head_only: bool = False) -> None:
        clean = self._clean_path()
        if clean == "/healthz":
            self._send(200, b'{"status":"ok"}', "application/json; charset=utf-8", head_only=head_only)
            return
        if clean == "/api/version":
            body = json.dumps({"version": APP_VERSION}).encode("utf-8")
            self._send(200, body, "application/json; charset=utf-8", head_only=head_only)
            return
        if clean not in {"/", "/index.html"}:
            self._send(404, b"Bulunamadi", "text/plain; charset=utf-8", head_only=head_only)
            return
        try:
            page = (ROOT / "index.html").read_bytes()
        except OSError:
            self._send(500, b"Arayuz dosyasi bulunamadi.", "text/plain; charset=utf-8", head_only=head_only)
            return
        self._send(200, page, "text/html; charset=utf-8", head_only=head_only)

    def do_HEAD(self) -> None:
        self._handle_get(head_only=True)

    def do_GET(self) -> None:
        self._handle_get(head_only=False)

    def do_POST(self) -> None:
        if self._clean_path() != "/api/analyze":
            self._send(404, b'{"error":"Not found"}', "application/json; charset=utf-8")
            return
        if not allow_request(self._client_ip()):
            self._send(429, '{"error":"Çok fazla istek gönderildi. Lütfen kısa süre sonra tekrar dene."}'.encode("utf-8"), "application/json; charset=utf-8")
            return
        try:
            length = int(self.headers.get("Content-Length", "0"))
            if length < 1 or length > 100_000:
                raise LookupError("İstek boyutu geçersiz.")
            payload = json.loads(self.rfile.read(length).decode("utf-8"))
            if not isinstance(payload, dict):
                raise LookupError("İstek biçimi geçersiz.")
            result = analyze(payload)
            body = json.dumps(result, ensure_ascii=False).encode("utf-8")
            self._send(200, body, "application/json; charset=utf-8")
        except LookupError as exc:
            body = json.dumps({"error": str(exc)}, ensure_ascii=False).encode("utf-8")
            self._send(400, body, "application/json; charset=utf-8")
        except (json.JSONDecodeError, UnicodeDecodeError, ValueError):
            self._send(400, '{"error":"İstek JSON biçiminde olmalı."}'.encode("utf-8"), "application/json; charset=utf-8")
        except Exception:
            self._send(500, '{"error":"Analiz sırasında beklenmeyen bir hata oluştu."}'.encode("utf-8"), "application/json; charset=utf-8")


def main() -> None:
    server = ThreadingHTTPServer((HOST, PORT), Handler)
    server.daemon_threads = True
    print(f"sukaX sunucusu başlatıldı: http://{HOST}:{PORT} (v{APP_VERSION})")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nSunucu durduruluyor...")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
