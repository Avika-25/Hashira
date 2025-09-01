import java.io.*;
import java.math.BigInteger;
import java.util.*;
import java.util.regex.*;

public class Main {
    // Rational number with BigInteger numerator/denominator
    static final class Rational implements Comparable<Rational> {
        final BigInteger num; // can be negative
        final BigInteger den; // always positive

        Rational(BigInteger n, BigInteger d) {
            if (d.signum() == 0) throw new ArithmeticException("Denominator cannot be zero");
            // normalize sign to denominator
            if (d.signum() < 0) {
                n = n.negate();
                d = d.negate();
            }
            // reduce
            BigInteger g = n.gcd(d);
            if (!g.equals(BigInteger.ONE)) {
                n = n.divide(g);
                d = d.divide(g);
            }
            this.num = n;
            this.den = d;
        }

        static Rational of(long v) {
            return new Rational(BigInteger.valueOf(v), BigInteger.ONE);
        }

        static Rational of(BigInteger v) {
            return new Rational(v, BigInteger.ONE);
        }

        Rational add(Rational other) {
            BigInteger n = this.num.multiply(other.den).add(other.num.multiply(this.den));
            BigInteger d = this.den.multiply(other.den);
            return new Rational(n, d);

        }

        Rational subtract(Rational other) {
            BigInteger n = this.num.multiply(other.den).subtract(other.num.multiply(this.den));
            BigInteger d = this.den.multiply(other.den);
            return new Rational(n, d);
        }

        Rational multiply(Rational other) {
            return new Rational(this.num.multiply(other.num), this.den.multiply(other.den));
        }

        Rational multiply(BigInteger k) {
            return new Rational(this.num.multiply(k), this.den);
        }

        Rational multiply(long k) {
            return multiply(BigInteger.valueOf(k));
        }

        Rational divide(Rational other) {
            return new Rational(this.num.multiply(other.den), this.den.multiply(other.num));
        }

        Rational negate() { return new Rational(this.num.negate(), this.den); }

        boolean isInteger() { return this.den.equals(BigInteger.ONE); }

        @Override public int compareTo(Rational o) {
            return this.num.multiply(o.den).compareTo(o.num.multiply(this.den));
        }

        @Override public String toString() {
            if (den.equals(BigInteger.ONE)) return num.toString();
            return num.toString() + "/" + den.toString();
        }
    }

    static final class Point {
        final int x; // from key name
        final BigInteger y; // parsed from base/value
        Point(int x, BigInteger y) { this.x = x; this.y = y; }
    }

    public static void main(String[] args) throws Exception {
        String input = readAll(System.in);
        if (input == null) input = "";
        input = input.trim();
        if (input.isEmpty()) {
            System.out.println("{}\n// Provide the JSON test input via STDIN.");
            return;
        }

        // Parse n and k
        Integer n = findInt(input, "\"n\"\\s*:\\s*(\\d+)");
        Integer k = findInt(input, "\"k\"\\s*:\\s*(\\d+)");
        if (n == null || k == null) {
            System.out.println("{\"error\":\"Missing n or k in input JSON\"}");
            return;
        }

        // Extract all entries "<index>": { "base": "..", "value": ".." }
        List<Point> points = new ArrayList<>();
        Pattern entry = Pattern.compile("\\\"(\\d+)\\\"\\s*:\\s*\\{([^}]*)\\}", Pattern.DOTALL);
        Matcher m = entry.matcher(input);
        while (m.find()) {
            String key = m.group(1);
            String body = m.group(2);
            // Ignore the keys block itself if matched (it might if it comes as a numbered key, but not here)
            if ("keys".equals(key)) continue;
            Integer base = findInt(body, "\\\"base\\\"\\s*:\\s*\\\"(\\d+)\\\"");
            String value = findString(body, "\\\"value\\\"\\s*:\\s*\\\"([0-9a-zA-Z]+)\\\"");
            if (base == null || value == null) continue;
            int x = Integer.parseInt(key);
            BigInteger y = parseInBase(value, base);
            points.add(new Point(x, y));
        }

        if (points.size() < k) {
            System.out.println("{\"error\":\"Insufficient points: have " + points.size() + ", need k=" + k + "\"}");
            return;
        }

        // Sort points by x and take first k
        points.sort(Comparator.comparingInt(p -> p.x));
        List<Point> chosen = points.subList(0, k);

        // Interpolate polynomial of degree m=k-1 using exact rationals
        int mdeg = k - 1;
        Rational[] coeffs = interpolate(chosen, mdeg);

        // Output JSON with coefficients a0..am
        StringBuilder out = new StringBuilder();
        out.append("{\n");
        out.append("  \"degree\": ").append(mdeg).append(",\n");
        out.append("  \"coefficients\": [");
        for (int i = 0; i < coeffs.length; i++) {
            if (i > 0) out.append(", ");
            out.append("\"").append(coeffs[i].toString()).append("\"");
        }
        out.append("]\n");
        out.append("}\n");
        System.out.print(out.toString());
    }

    static Rational[] interpolate(List<Point> pts, int degree) {
        // result polynomial initialized to zero
        Rational[] res = new Rational[degree + 1];
        Arrays.fill(res, Rational.of(0));

        int k = pts.size();
        for (int i = 0; i < k; i++) {
            int xi = pts.get(i).x;
            BigInteger yi = pts.get(i).y;

            // Build basis polynomial Li(x) = prod_{j!=i} (x - xj) / (xi - xj)
            Rational[] basis = new Rational[1];
            basis[0] = Rational.of(1);
            BigInteger denom = BigInteger.ONE;

            for (int j = 0; j < k; j++) if (j != i) {
                int xj = pts.get(j).x;
                // basis *= (x - xj)
                basis = multiplyByMonomialXMinusC(basis, BigInteger.valueOf(xj));
                // denom *= (xi - xj)
                denom = denom.multiply(BigInteger.valueOf(xi - (long)xj));
            }

            // scale basis by yi/denom
            Rational scale = new Rational(yi, denom);
            Rational[] term = scalePoly(basis, scale);

            // add to result
            res = addPoly(res, term);
        }
        return res;
    }

    static Rational[] addPoly(Rational[] a, Rational[] b) {
        int n = Math.max(a.length, b.length);
        Rational[] r = new Rational[n];
        for (int i = 0; i < n; i++) {
            Rational ai = i < a.length ? a[i] : Rational.of(0);
            Rational bi = i < b.length ? b[i] : Rational.of(0);
            r[i] = ai.add(bi);
        }
        return r;
    }

    static Rational[] scalePoly(Rational[] a, Rational s) {
        Rational[] r = new Rational[a.length];
        for (int i = 0; i < a.length; i++) r[i] = a[i].multiply(s);
        return r;
    }

    // Multiply polynomial by (x - c), where c is integer BigInteger
    static Rational[] multiplyByMonomialXMinusC(Rational[] a, BigInteger c) {
        int d = a.length - 1;
        Rational[] r = new Rational[d + 2];
        // r[0] = -c * a[0]
        r[0] = a[0].multiply(c).negate();
        for (int i = 1; i <= d + 1; i++) {
            Rational ai_1 = a[i - 1];
            Rational ai = (i <= d) ? a[i] : Rational.of(0);
            // r[i] = a[i-1] - c*a[i]
            r[i] = ai_1.subtract(ai.multiply(c));
        }
        return r;
    }

    static Integer findInt(String s, String regex) {
        Matcher m = Pattern.compile(regex, Pattern.DOTALL).matcher(s);
        if (m.find()) {
            try { return Integer.parseInt(m.group(1)); } catch (Exception ignored) {}
        }
        return null;
    }

    static String findString(String s, String regex) {
        Matcher m = Pattern.compile(regex, Pattern.DOTALL).matcher(s);
        if (m.find()) return m.group(1);
        return null;
    }

    static BigInteger parseInBase(String value, int base) {
        BigInteger b = BigInteger.valueOf(base);
        BigInteger res = BigInteger.ZERO;
        for (int i = 0; i < value.length(); i++) {
            char ch = value.charAt(i);
            int digit = charToDigit(ch);
            if (digit < 0 || digit >= base) throw new IllegalArgumentException("Invalid digit '" + ch + "' for base " + base);
            res = res.multiply(b).add(BigInteger.valueOf(digit));
        }
        return res;
    }

    static int charToDigit(char ch) {
        if (ch >= '0' && ch <= '9') return ch - '0';
        if (ch >= 'a' && ch <= 'z') return 10 + (ch - 'a');
        if (ch >= 'A' && ch <= 'Z') return 10 + (ch - 'A');
        return -1;
    }

    static String readAll(InputStream in) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (BufferedReader br = new BufferedReader(new InputStreamReader(in))) {
            char[] buf = new char[4096];
            int n;
            while ((n = br.read(buf)) != -1) sb.append(buf, 0, n);
        }
        return sb.toString();
}
}
