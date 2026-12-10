# Absolute convergence of real covered intertwining integrals

`kpRealCoveredIntertwiningConvergence` proves
`KPRealCoveredIntertwiningConvergenceStatement`. For a continuous inducing
section of the adelic Kazhdan–Patterson cover, the canonical real upper
unitriangular lift acts trivially on the left. If the real exponents
\(\lambda_i\) are strictly decreasing, then for every Weyl permutation \(s\),
every real lift \(b\) projecting to \(s^{-1}\), and every adelic evaluation
point \(g\), the integrand \(x \mapsto f(b\,\widetilde{n(x)}\,g)\) is
integrable for the product of Lebesgue measures in the inversion coordinates.
The projection of the adelic cover is assumed to be a local homeomorphism,
and the central coefficient group is killed by the covering degree.

This is the common dominant chamber form of the real convergence assertion
in Proposition I.6.1 of Kazhdan and Patterson, *Metaplectic forms*, Publ.
Math. IHÉS 59 (1984), printed p. 102.

The canonical real upper lift agrees with the canonical adelic one, whose
column decomposition gives the upper invariance from the block law. The
inducing norm law makes the norm of the section constant along projection
fibers. The open projection then gives a continuous descended norm.
For fixed \(g\), its values on the real orthogonal subgroup translated by the
projection of \(g\) are bounded by compactness. In the real Iwasawa
decomposition \(u t k\), the positive diagonal \(t\) is an \(n\)-th power,
so any lift of it lies in the inducing subgroup. Its norm multiplier is the
spherical weight with exponents \(\lambda_i+\rho_i\). Upper invariance then
bounds the norm of the integrand by a constant times that weight evaluated at
\(s^{-1}n(x)\).

For each inversion \(i<j\), strict dominance gives
\((\lambda_i+\rho_i)-(\lambda_j+\rho_j)>j-i\), the real root condition for
`positiveIntegral_spherical_lt_top`. This proves integrability of the
majorant. The continuous local upper lift gives measurability of the
integrand, so the majorant yields absolute convergence.
