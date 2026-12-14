# From level Hecke traces to orbital integrals

`HasTraceZeroCorner μ f` expresses the following two conditions at a compact open level realizing the test function via the normalized corner map. There is a bound $d$ such that complex matrix representations of sizes at most $d$ separate the level Hecke algebra, and all matrix traces of the corresponding level element vanish through size $d^2$.

The theorem `kpGoodRegularOrbitalVanishing_of_traceZeroCorner` deduces vanishing of every good regular orbital integral from these conditions. It applies to a locally split central extension by roots of unity of a positive-rank general linear group over a characteristic-zero nonarchimedean local field. The measures on the group, centralizer and quotient are those in `KPGoodRegularOrbitalVanishing`.

The proof combines the following results.

1. The level trace calculation `MatrixSeparation.integral_eq_zero_of_contraction` gives zero Haar integral against every locally constant integer test with class power lifts. The cover has the required power contraction by `hasPowerContraction_localSplitGL` and admits two-sided Haar measure by unimodularity.
2. The good regular locus admits class separation and the indicator of each invariant clopen subset of the group contained in this locus has class power lifts, by `KPClassPowerLifts`.
3. For each compatible quotient measure, regularity and right invariance give an invariant orbital distribution by `KPDensityInvariantImplications`. It kills functions vanishing on the class by the definition of the orbit function. Thus `OnConjugacyClass.eq_zero_of_class_integrals` applies and gives the required vanishing.

The argument is a reduction to matrix traces at one level. Its hypotheses include both the bound and trace vanishing at that level.
