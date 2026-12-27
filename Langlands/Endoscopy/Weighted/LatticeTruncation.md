# Change of base chamber in the truncated equations

For a height block $B$, a chamber $P$, a space $L$ and an additive subgroup $\Gamma$ of $a\cap L^\perp$, `IntegralBase` means that the projection of $H_P$ belongs to $\Gamma$ at every point of every class.

[Subtracting the height at $P$](BasedFaceHeights.md) translates the face body by the **positive** projection of $H_P$, since the vertices are projections of the negative heights. `based_faceBody` proves this by writing the new range of vertices as a translated image and commuting translation with convex hull. The translation vector can vary with the class and the orbit point.

`Truncation.hits_translate` reindexes the sum over $\Gamma$ by adding the translation vector. This works for the extended nonnegative count with no finiteness requirement. Under `IntegralBase` the real weights therefore agree pointwise for every truncation parameter. Integration with the unchanged density gives the same truncated face in each class. `TruncationData.spectrum_iff` concludes that the [generic trace calculation](GenericTruncatedTrace.md) can use the Fourier equations with the original heights.
