# Source frequencies of interval contours

`HeightIntervalChart.MatchesRanks d` requires the rank of each interval to equal $d_i+1$ at every block slot $i$ assigned to it. This holds for `datumSingletonChart`. Under this condition `datumExpansion` repeats the centres at their respective slots. Reindexing the weighted sum by the slot equivalence gives the centre equation because the sum over each interval contributes its length as a factor. Each interval has a slot, so expansion is injective.

`DatumGramContour.sourceMatrix` represents a linear extension of the inverse real chart `centreEquiv.symm`. Choose a linear left inverse of the inclusion of the centred subspace and evaluate the composite on the coordinate basis. `sourceMatrix_apply` specifies the matrix action on centred tuples, independently of the extension. `sourceMatrix_parameter` then recovers the original shifted height parameter from the complex singleton tuple, using the factor $2\pi$ in `imaginaryEquiv`.

For any chart matching the ranks, `injective_planeFrequency` expresses the frequency as the composition of the inverse Euclidean centre coordinates, `datumExpansion`, the inverse real source chart and division by $2\pi$. Each step is injective. This supplies the hypothesis of `HeightIntervalChart.laplace_strip_decay` for the source transform.
