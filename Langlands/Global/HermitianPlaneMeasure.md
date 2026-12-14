# Product measure on the real hyperbolic plane chart

Let A be a finite-dimensional normed real algebra with involution τ. Assume that the two regular multiplications have equal determinants. Given additive Haar measure dx on A, `exists_measurePreserving_unitPlaneChart` gives a multiplicative Haar measure dy on the units for which

$$
(y,u) \longmapsto (y,\tau(y)^{-1}u)
$$

sends dy times dx to dx times dx. Thus the product coordinate is u = τ(y)z in the original pair (y,z).

The chart is an open embedding by the continuity of inversion in the unit group and openness of the unit locus. Pull the additive product measure back through the chart. The plane action from `HermitianPlaneAction` implements multiplication in y. For fixed y, translation in u acts by additive translation in z. Taking sections of measurable sets and applying the product measure formula gives left invariance under the product group. The pulled-back measure is finite on compact sets and positive on nonempty open sets by the open embedding. Haar uniqueness gives the desired product decomposition with the scalar absorbed into dy. Finally the chart image has full measure by the scalar translation criterion in `RealUnitCutoff`.
