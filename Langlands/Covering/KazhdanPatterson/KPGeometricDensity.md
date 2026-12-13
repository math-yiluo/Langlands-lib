# The geometric equivalence in Kazhdan density

For a locally split central extension of the positive rank general linear group by roots of unity over a characteristic zero nonarchimedean local field, `kpMem_conjugationDifferenceSpan_iff_goodRegularOrbitalVanishing` proves the equivalence of the first two conditions in `KPKazhdanDensityStatement`. It applies to an anti-genuine test function for a faithful coefficient character. It uses no special formula for the cocycle.

`KPGoodRegularOrbitalVanishing` quantifies over good lifts of elements with separable characteristic polynomial. For each such lift it requires zero orbital integral with every centralizer Haar measure invariant on the right and every quotient measure compatible with that centralizer measure and the fixed ambient Haar measure.

The argument is derived from W.-W. Li, *La formule des traces pour les revêtements de groupes réductifs connexes II*, §§4.2 and 5.5 and Théorème 5.8.10, pp. 854–856.

* A good regular orbital integral annihilates conjugation differences by `kpGoodRegularOrbitalIntegral_eq_zero_of_mem_conjugationDifferenceSpan`. Compatibility supplies right invariance and regularity of the quotient measure.
* Conversely, `kpCharpoly_separable_of_mem_regularSet` uses the scalar extension argument of `Langlands.BaseChange.SemisimpleOrbitalVanishing`. After extension to the algebraic closure, `regularMatrixProduct` gives a diagonal representative with distinct entries. Applying Cayley–Hamilton to that diagonal representative supplies as many distinct roots as the degree of the characteristic polynomial. This verifies the separability needed at good lifts.
* At a lift failing goodness, `antiGenuine_orbitalIntegral_eq_zero_of_not_good` applies because the centralizer is closed and second countable, its Haar measure is regular, and the compatible quotient measure is nonzero, regular and right invariant. Hence `kpRegularOrbitalVanishing_of_good` gives vanishing above the full regular set.
* `kpDistribution_eq_zero_of_regularOrbitalVanishing` then gives vanishing against every invariant distribution. The coefficient group is finite and central, so `Distribution.mem_conjugationDifferenceSpan_antiGenuine_iff` recovers the span with anti-genuine generators.
