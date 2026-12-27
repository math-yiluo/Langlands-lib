# Reordering measures on the rational flags

In AGIKMS, Theorem 6.5.1 (p. 114), the two reorderings occur on opposite sides of the Weyl operation. This module compares the integration measures needed to move the inducing identification past the reordering in the diagram.

`FlagSeries.compactVolume` pushes the quotient measure of `FlagVolume` through the Weyl chart. Its geometric data are the two rational parabolics and the representative. The covering proofs for the source and pulled-back radicals have no effect on the result. `OrderedEdge.measure_eq` identifies this construction with the measure of each original convergent integral. `Series.IntegralData.sourceChart_measure` transports it through the change of norm coordinates by eliminating the equality of charts.

`FlagTorus.Frame.Rectangle.reorderMeasures` applies these facts to both vertical changes, with the same parabolics and identity representative. Equal prescribed compact orbit masses give equal Weyl measures, expressed by heterogeneous equality because of the chart transport. The two initial parameters need only belong to their respective convergence sets. This comparison does not assert convergence at the marked point or agreement of the normalizing fractions.
