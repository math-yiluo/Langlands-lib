# The rank-one Gindikin–Karpelevich factor

Let \(s\) be the simple reflection in the adjacent positions \(k,k+1\),
\(\pi\) a uniformizer, and \(q\) the residue cardinality.
`intertwining_simpleReflection_at_one` evaluates the spherical integral
at the identity for an arbitrary additive Haar measure \(\mu\). With
\(z=\chi(e_k-e_{k+1})q\) and \(|z|<1\), the value is
\[
\mu(\mathcal O)\frac{1-q^{-1}z}{1-z}.
\]

The integral has one additive variable. Compact invariance gives the
value one on \(\mathcal O\). For \(n\geq 0\), the shell
\(\pi^{-(n+1)}\mathcal O\setminus\pi^{-n}\mathcal O\) has Iwasawa
exponent \((n+1)(e_k-e_{k+1})\) and mass
\(\mu(\mathcal O)(q^{n+1}-q^n)\) by Haar scaling. The absolute
convergence bound for the positive norm character allows the integral
to be split over these disjoint shells and \(\mathcal O\). Each shell
contributes \(\mu(\mathcal O)(1-q^{-1})z^{n+1}\), which sums to the
displayed factor after adding the integer-ring term.

This is the linear rank-one spherical calculation underlying the
simple-root integral in D. A. Kazhdan and S. J. Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.2, pp. 63–65.
