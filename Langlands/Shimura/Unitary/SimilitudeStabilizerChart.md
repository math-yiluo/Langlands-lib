# The Harris real chart identifies the archimedean stabilizers

`archimedeanCentralizerChartEquiv` restricts the real group chart
`HarrisSignatureCharts.realSimilitudesEquiv` to the stabilizer
of the real Kottwitz homomorphism and the matrix group
`harrisKInfinity`. In the chart, the underlying similitude
unit is mapped by the real matrix algebra isomorphism.

The actual Kottwitz homomorphism is the conjugate of
`CentralSimpleUnitaryData.realComplexHom`. The latter was defined by
transporting the corrected Harris matrix homomorphism through the
inverse chart. Commutation with its values is therefore transported
by the algebra isomorphism. Complex conjugation permutes the
arguments, so it leaves the centralizer condition unchanged. This
gives the multiplicative equivalence with the stated underlying values.

For the real homomorphism and its role in the complex quotient, see
Kottwitz, *Points on Some Shimura Varieties over Finite Fields*,
§4, and Harris–Taylor, *The Geometry and Cohomology of Some Simple
Shimura Varieties*, III.1.
