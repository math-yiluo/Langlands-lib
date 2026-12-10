# Exponential normalization along a ray

Let \(f\colon\mathbb R\to\mathbb C\). If \(e^{-tz}f(t)\) tends to a
nonzero limit as \(t\to+\infty\), then boundedness of \(e^{-tw}f(t)\)
for large \(t\) implies \(\operatorname{Re}z\le\operatorname{Re}w\).
If the real parts are equal and \(e^{-tw}f(t)\) converges, then \(z=w\).

This is the scalar comparison used with the coefficient bound and the
nonzero asymptotic in Borel and Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups* (2nd ed., 2000),
IV.4.8–4.9. The exponents in the statement include any common
half-density term in the normalization.

The proof of the real inequality factors the first normalization as
\(e^{t(w-z)}\) times the second. If \(\operatorname{Re}w<\operatorname{Re}z\),
the norm is bounded by a fixed multiple of a decaying real exponential,
contradicting the first limit. For the complex comparison, the ratio
of the two normalizations tends to a limit of norm one because it
agrees eventually with \(e^{t(z-w)}\). Translating \(t\) by any real
\(s\) preserves the limit and multiplies it by \(e^{s(z-w)}\).
Cancelling the nonzero limit and differentiating at \(s=0\) gives
\(z-w=0\).
