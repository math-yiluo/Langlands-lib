# Right invariance of Haar measures in the signature charts

`localPointHaar` is the standard `Measure.haar` on the group of points at a
place of a number field, for an affine group scheme locally of finite type.
For a connected reductive group, `localPointHaar_rightInvariant` proves its
right invariance. `localPointHaar_chart_rightInvariant` gives the same conclusion
for any Haar measure in a topological group chart, including the complex
matrix chart of a division group when the reductivity hypothesis holds.

`definite_rightInvariant` applies to every Haar measure on the definite
unitary factor. `distinguished_rightInvariant` applies to every Haar measure
on the distinguished factor given signature charts and connected reductivity
of the rational unitary group.

## Origin and proof

The second part of `adelicHaarUnimodularity` supplies right invariance on the
adelic group. Split off a singleton set of places with
`splitProductMeasure_rightInvariant_factors` and evaluate at its sole index.
Haar uniqueness transports the result along any continuous multiplicative
equivalence with continuous inverse.

The definite factor is compact by `compactSpace_harrisDefiniteFactor`.
For the distinguished factor, use `unitaryArchimedeanChartContinuousEquiv`
and `harrisUnitaryProductEquiv` to identify the real points with the product
of this factor and the compact complement. The product of the given Haar
measure and a Haar measure on the complement is right invariant by the chart
result. The complement has finite positive mass, so
`isMulRightInvariant_fst_of_prod` gives the assertion on the first factor.
