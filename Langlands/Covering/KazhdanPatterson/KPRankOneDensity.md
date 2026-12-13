# Kazhdan density for rank-one covers

`kpRankOne_kazhdanDensity` proves the four-way equivalence of Li,
*La formule des traces pour les revêtements de groupes réductifs connexes II*,
Théorème 5.8.10, pp. 854–856, for locally split central extensions of
`GL₁(F)` by the group of `n`-th roots of unity. The local field has
characteristic zero. The test transforms by the inverse of the faithful
coefficient character. The proof of the spectral implication in this rank
uses finite quotients.

`kpRankOneCentralPeriod` equips the cover with the determinant order. This
grading is locally constant. Its kernel is closed and lies over the compact
set of scalars of absolute value one, so properness of the projection gives
compactness. The preimage of the open subgroup of `n`-th powers is central,
since every matrix in rank one equals the scalar of its determinant. A
central lift of the `n`-th power of a uniformizer gives degree `n`.

The central quotient is compact by `kpRankOne_compactSpace_centralQuotient`.
Because the base group is abelian, every good lift is central. Hence
`KPTemperedTraceVanishing.eq_zero_of_centralPeriod` forces the test to
vanish there. Its orbital integrand is then identically zero. This proves
`kpRankOne_goodRegularOrbitalVanishing_of_tempered`, which uses all tempered
characters and requires no transformation law on the test.

For an anti-genuine test, `genuine_of_distribution_ne_zero` permits the
restriction to genuine tempered representations. This gives (4) implies (2).
The equivalence of (1) and (2) is `kpMem_conjugationDifferenceSpan_iff_goodRegularOrbitalVanishing`.
Conjugation invariance gives (1) implies (3), and (3) implies (4) by restriction.
