# The two multiplier-one groups

The degree-two coordinates in `SimilitudeQuadraticExtension` give a direct
comparison with the unitary and linear groups. This calculation specializes
the subgroup and associated-element comparison of Clozel (1990), §6.1,
pp. 282–285.

`SimilitudeModel.kernelEquivUnitary` promotes the identification of the
multiplier kernel with the fixed group to a topological group isomorphism.
The two maps forget and insert the scalar coordinate one. On the doubled
algebra the linear group splits as a pair of copies of the original linear
group. If $θ$ denotes the original inverse-adjoint twist, the doubled twist
maps $(g,h)$ to $(θ(h),θ(g))$. Thus the fixed group is parametrized by
$(g,θ(g))$, with continuous inverse given by projection onto the first copy.
This defines `QuadraticUnitaryCoordinates.linearEquiv` on the upper kernel.
The level condition on both coordinates reduces to the level condition on
$g$ since the twist preserves the order units. The scalar generator exchanges
the copies, inducing $θ$ on this parametrization.

In `pair_norm` the ordered norm becomes $(gθ(g),θ(g)g)$. Base change is
diagonal, and the multiplier condition holds automatically in the two
kernels. Hence projection sends relative association to conjugacy with
$gθ(g)$. Conversely, if $h$ conjugates the base element to $gθ(g)$, then
$g^{-1}h$ conjugates it to $θ(g)g$. This pair of conjugators proves the
reverse implication in `isNormOf_iff` without a regularity assumption.
