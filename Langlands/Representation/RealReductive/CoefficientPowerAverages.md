# Local power averages for coefficients

`coefficientNormPower R f p` is the function \(g\mapsto |f(g)|^p\) on
\({}^0G\). For a continuous centre-finite, compact-bifinite function \(f\),
an inner-type group with a minimal parabolic pair, and real \(p\ge 1\),
`exists_coefficient_haarDoubleIntegral_bound` gives, for every compact
identity neighborhood \(C\) in \({}^0G\), a constant \(B\ge 0\) such that
\[
 |f(g)|^p \le B\int_C\int_C |f(xgu^{-1})|^p\,d\mu(x)\,d\mu(u)
 \quad(g\in {}^0G).
\]
Here \(\mu\) is Haar measure on \({}^0G\).

The proof first applies Jensen's inequality for the convex power function
to the normalized integral in `exists_coefficient_localIntegral_bound`.
Clearing the volume factors gives the corresponding one-sided bound on
powers. Apply this bound on the right with \(C^{-1}\), change variables by
inversion using `isInvInvariant_zeroGroup_haar`, and apply the left bound
with \(C\) inside the integral. The integrability needed for comparison
follows from continuity on the compact product and Fubini's theorem.
