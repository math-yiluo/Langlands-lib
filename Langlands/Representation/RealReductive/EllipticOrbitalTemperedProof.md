# Uniform temperedness on the elliptic regular locus

`ellipticOrbitalTempered` deduces `EllipticOrbitalTemperedStatement R`
from `compactCentralizerLength` and `EllipticConjugation.orbital_bound`.
One seminorm suffices. Both derivative words
are empty, and its exponent is fixed before the compact set of parameters.

## Choice of seminorm and group

Let \(H={}^0G\), with the prescribed Haar measure \(\mu\). Write
\(\Xi\) and \(\sigma\) for the spherical function and Cartan length of
\(G\) restricted to \(H\). Choose \(s\geq0\) by `xiSquareWeightIntegrable`
so that
\[
 I=\int_H \Xi(x)^2(1+\sigma(x))^{-s}\,d\mu(x)<\infty.
\]
For a nonnegative test \(f\), let \(p(f)\) be the order-zero Schwartz
seminorm with exponent \(s\). The membership hypothesis makes this finite.
`HarishChandraSchwartz.norm_le_of_nu` gives
\(f(g)\leq p(f)\Xi(g)(1+\sigma(g))^{-s}\). This step uses only the
order-zero bound, so no support estimate is needed.

The structure `R.zeroReductive hR` on \(H\) has the same Cartan length
as the restriction of the original one. Indeed its Cartan factors map to
Cartan factors in \(G\) by `zeroReductive_maximalCompact` and
`coe_exp_zeroReductive`, and the trace norm uses the same ambient algebra
and involution. Its compact factor is the copy in \(H\) of \(K\), the
maximal compact subgroup of \(G\). Elliptic regularity gives compactness of
\(Z_G(y)\cap H\), whose preimage under the closed embedding of \(H\) is
\(Z_H(y)\). This is the only use of elliptic regularity.

## Compact average

Fix a compact family \(C\) in the elliptic regular set of \(H\). Apply
`orbital_bound` on \(H\) with `compactCentralizerLength` and the continuous
right \(K\)-invariant function \(\Xi\). This supplies a compact set
\(T\subseteq H\) and a finite constant \(B\) such that, for \(y\in C\),
\[
 \int_H \Xi(x^{-1}yx)(1+\sigma(x^{-1}yx))^{-s}\,d\mu(x)
 \leq B\int_H (1+\sigma(x))^{-s}
   \int_T \Xi(x^{-1}gx)\,d\mu(g)\,d\mu(x).
\]

Put \(U=K^{-1}T\). For each \(k\in K\), left invariance bounds the
inner integral by \(\int_U \Xi(x^{-1}kgx)\,d\mu(g)\), since \(kU\)
contains \(T\). Average in \(k\) against probability Haar measure and
apply Tonelli. The spherical product formula
`integral_sphericalXi_mul_compact_mul` evaluates the new inner integral as
\(\Xi(x^{-1})\Xi(gx)\). By `sphericalXi_inversion` the first factor is
\(\Xi(x)\). By `hasCompactTranslateBounds_sphericalWeight` at exponent
zero the second is at most \(L\Xi(x)\) uniformly for \(g\in U\).
Thus the integral over \(T\) is bounded by
\(L\mu(U)\Xi(x)^2\). The required constant is \(B L\mu(U) I\), finite by
compactness of \(U\) and the original choice of \(s\). All integrations of
nonnegative functions in the comparison are extended nonnegative integrals.

This gives a direct argument for the estimate motivated by the compact
Cartan case of Harish-Chandra (1975), §17, Theorem 1, printed pp. 145–146,
as described in `EllipticOrbitalTemperedStatement`. It needs no transfer
of a normalized Cartan integral or a connected-group theorem. The spherical
identities use the original Iwasawa coordinates of \(G\), and the estimates
apply to the entire zero group, including its nonidentity components.
