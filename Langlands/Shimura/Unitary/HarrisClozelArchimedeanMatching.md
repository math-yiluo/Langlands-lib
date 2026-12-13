# Stable matching for the cohomological real test

Fix a signature chart and an enumeration of the real embeddings of the
totally real field. `realDivisionMeasure` and `realUnitaryMeasure` transport
the product measures from these factors back to the groups at rational
infinity. They are independent of the coefficient representation. The
Haar lemmas use the Haar property of the factors and, on the unitary side,
their right invariance as in `factorMeasure_haar`. Each real unitary factor
is σ-compact as a continuous image of the group at rational infinity, so its
Haar measure is σ-finite.

For right-invariant Haar measures and finite-dimensional coefficients,
`isMatchingAt_archimedeanTests` proves `IsMatchingAt` for the product of
the twisted tests and the pullback of `unitaryTest` through
`unitaryArchimedeanChartContinuousEquiv`. In particular the unitary test
uses the same compact-factor normalization as in the cohomology criterion.

## Origin and proof

`realFactorsUnitaryEquiv_val` follows by evaluating the inclusion of unitary
points into division points with `affinePointsEquiv_unitaryDivisionInclusion`
and applying the signature matrix chart. This identifies the matrices in
`HarrisClozelRealPlaceCharts` with those in `HarrisUnitaryArchimedeanTopology`.
Reindex the tuple of unitary points by the real embeddings and apply
`unitaryTest_eq_prod` from `HarrisClozelArchimedeanFactors`. Its
`associated_factor` then supplies the hypotheses of `isMatchingAt_real`
from `HarrisClozelTraceFamily`.
