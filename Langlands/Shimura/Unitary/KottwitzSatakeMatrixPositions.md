# Matrix position projections in the unitary chart

The completed-place matrix presentation of `UnramifiedChart` gives an entrywise projection for any set of matrix positions. The projection keeps those positions in every factor and sets the other entries to zero. `matrixPositionProjection` extends this operation from the base field to a coefficient field \(S\) along the supplied map \(f\) by applying the projection to the base tensors of a rational basis of \(A\) and extending \(S\)-linearly.

When \(f\) is compatible with the embeddings into the geometric field, `GeometricChart.coordinatesOver_matrixPositionProjection` shows that the extended projection acts by the same mask on the geometric matrices. The proof first compares the coordinate maps on tensors from the base field, then uses the base-changed basis to pass to all tensors.

Injectivity of geometric coordinates shows that the projection is idempotent and commutes with compatible changes of coefficients. In positive matrix size it commutes with the involution whenever the mask is invariant under \((k,l)\mapsto(\operatorname{rev}l,\operatorname{rev}k)\), the position permutation of the chart involution.
