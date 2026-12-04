# Entire functions of polynomial growth

`exists_polynomial_of_entire_growth` is the polynomial case of
Liouville's theorem. Let \(f\) be an entire complex function, \(C \ge 0\)
and \(d\) a natural number, with \(|f(z)| \le C|z|^d\) whenever
\(|z| \ge 1\). Then a complex polynomial of degree at most \(d\) agrees
with \(f\) everywhere.

The proof shows that the Taylor derivatives of \(f\) at the origin
vanish in orders above \(d\). Cauchy's estimate on the circle of radius
\(r \ge 1\) bounds the \(n\)-th derivative by \(n!\,C r^{d-n}\). For
\(n > d\) this tends to zero as \(r\) grows. The polynomial is the
truncation of the Taylor series at degree \(d\), and the Taylor series
of an entire function converges to it everywhere.
