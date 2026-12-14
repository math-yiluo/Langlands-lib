# Independent Haar normalizations in polynomial trace comparison

`KPRankTwoPolynomialTrace.changeHaar` allows independent changes of the
linear and covering Haar families used to evaluate the product characters
in [polynomial comparison](KPRankTwoPolynomialTrace.md). It takes second
countable locally compact totally disconnected Hausdorff groups with
Borel measurable structures at the finitely many test places. The test
relation is fixed. In particular the orbital condition of the rank-two
comparison quantifies over right-invariant regular quotient measures and
has no dependence on these character measures.

For an old Haar family $\mu$ and a new one $\nu$, `kpTraceHaarRatio` is
the product over the places of `haarScalarFactor` for $\mu_v,\nu_v$,
viewed as a complex number. Each factor is positive, so this product is
nonzero, also for the empty family. Haar uniqueness on each group gives
$\mu_v=c_v\nu_v$ for the factor $c_v$. By
`BaseChange.distribution_smul_measure` the distribution character for
$\mu_v$ is $c_v$ times the one for $\nu_v$. Multiplying these equalities
proves `kpTraceHaarRatio_mul`.

`KPRankTwoPolynomialTrace.of_proportional` multiplies each covering weight
by the corresponding old-to-new trace factor and the distinguished scale
by the nonzero ordinary factor. All the weighted coefficients are then
unchanged. Thus the original auxiliary coefficients and polynomial bounds
work with the new weights. Applying this argument with the two Haar
ratios proves the assertion. This rescaling leaves the global quotient
measure and the spectral data fixed.
