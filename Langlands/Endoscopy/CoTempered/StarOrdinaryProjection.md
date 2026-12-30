# The ordinary two-block comparison

`StarOrdinaryProjectionStatement` supplies `TableLevi.HeadCoordinates` for the test `StarFamilyPositions.LastTensor`. Let Δ have rank m, length d greater than one and degree n. Put l = m(d − 1). An equivalence along the presentation parabolic identifies its linear action with a smooth representation S of GLₙ evaluated on a map q to GLₙ.

`StarOrdinaryProjection.Face` uses the ordinary block shape (m,l). The radical of the endpoint parabolic maps into the ordinary GL radical under q. The embedded endpoint maps into a normalizing subgroup of the block Levi with diagonal coordinates (z,1). Both subgroups have trivial residual projection. The presentation half character is trivial on the first subgroup, and on the second its product with the inverse half character of the endpoint equals the inverse half character of the GL radical. Closedness of the GL radical and normalization are explicit hypotheses.

These conditions yield the tensor comparison for any smooth representation on the first block. The second block carries a nonzero head of the initial segment of length d − 1. No assertion about the Jacquet module of an arbitrary S follows here. The further application to a head S uses `StarFamilyPositions` and `StarSegmentActions`.

This is a coordinate reduction for the segment calculation in AGIKMS, §7.5, pp. 131–132, and Appendix C, Theorem C.4.4(1), pp. 175–176. It separates the parabolic geometry from existence of a head on the remaining block.
