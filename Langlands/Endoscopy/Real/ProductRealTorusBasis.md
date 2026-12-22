# Plane coordinates of the even-dimensional standard lift

Take a shape with `s.NO` equal to $2(m+1)$. Choose an enumeration $E$ of its
planes by `Half m`, the $m$ ordinary indices with one extra point. The weight
at the extra point is zero. `TorusCocycle.stableExponent` transports this list
of integral weights along $E$.

`Blocks.matrix_mulVec` evaluates a reindexed block diagonal matrix on one
block of a column. After summing over the disjoint union of the blocks, every
term with the wrong block index vanishes. `planeProjection` reads the resulting
two coordinates with the inverse of the basis map used by `RealPlane.gl`.
`evenBasis` collects these projections. They determine the input vector because
even dimension excludes a residual line, and the two spaces have equal dimension.

`planeProjection_action` intertwines the standard lift of any torus cocycle
with the two-dimensional action attached to each corrected coordinate. For
`ofWeights` applied to the transported stable list, `stable_res` identifies
the corrected restriction with the character $(z/\bar z)^{k_i}$ of
`RealPlaneStatement`. Hence `evenBasis_action` gives precisely the actions
of `IsWeightBasis` in `RealTorusStatement` in column coordinates, including the
swap at $j$ on the plane of weight zero. The argument uses the actual block
construction of `ProductRealTorusLift` and requires no ordering or regularity
assumption on the other weights.
