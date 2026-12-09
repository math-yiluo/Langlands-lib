# Independence of the order in finite similitude volumes

`Langlands.Global.similitudeCongruenceVolumeOrderIndependence` proves
`Langlands.Global.SimilitudeCongruenceVolumeOrderIndependenceStatement`.

For two nested full rational orders, the local completions agree outside a finite set of places. Each coefficient of the rational change of basis is integral at almost every place by the restricted product condition on its diagonal finite adele. At any place where all coefficients are integral, the coordinate formula for changing bases sends the integral span of the larger order's basis into the integral span of the smaller order's basis. Monotonicity of closure and of the image under evaluation supplies the reverse inclusion.

At each exceptional place, `exists_orderCongruence_relIndex_eq` compares the group and Lie lattice indices using the common local exponential-volume factor. The valuation subring is the closed unit ball in the completion. A sufficiently large power of the underlying rational prime takes the level inside the comparison radius, and multiplication by any natural number keeps it there. The product of these prime powers is a positive level that works at every exceptional place. The group and completed Lie lattice indices factor over this finite set, and completion preserves the relative index of the rational Lie lattices.

For nested orders, translation invariance expresses the measure of the larger congruence subgroup as the index times the measure of the smaller subgroup. The absolute trace Gram determinant of the smaller Lie lattice is the determinant of the larger one multiplied by the square of the same index, by `abs_traceGramDet_eq_relIndex_sq`. These identities give the equality of the squared volumes times the absolute determinants by multiplication, including when a determinant is zero.

For arbitrary full orders their intersection is a full order. Taking a basis of its congruence Lie lattice and comparing with each original order gives the equality at every positive multiple of the product of the two comparison levels.
