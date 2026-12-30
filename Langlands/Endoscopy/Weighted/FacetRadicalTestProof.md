# Normalized radical measures for two facet charts

`Langlands.Endoscopy.Weighted.Facet.radicalMeasure` proves `RadicalMeasureStatement`
from `FacetRadicalTest`. At the given rational position and depth, both
parabolics admit `RadicalMeasure` data for the same integral functional
and the same positive grid denominator. Among the roots in \(R\), the
functional vanishes exactly on \(T\) and is nonnegative exactly on \(q\).

The proof applies `radicalMeasure_of_fixerJacobian` from
`FacetFixerRadicalAssembly` with `fixerJacobian` from `FacetFixerChartVolumeProof`
twice, once in the universe of each field. In each chart the Jacobian
compares group Haar measure normalized on the radical part of the full
fixer with additive Haar measure normalized on the depth-zero lattice
in the Lie radical. The assembly supplies positivity of the fixer mass
and continuity and bijectivity of the displacement for regular elements.

The remaining steps are those of `radicalMeasure_of_fixerRadical` in
`FacetRadicalTestReduction`. It transports the functional from the first
parabolic to the second chart and enlarges a common coordinate grid to
include the depth and root values of the position. For each field it
rescales an arbitrary group Haar measure by the inverse fixer mass and
uses the resulting pushforward identity to transfer integrability and
obtain the discriminant-weighted integral formula in `RadicalMeasure.change`.
