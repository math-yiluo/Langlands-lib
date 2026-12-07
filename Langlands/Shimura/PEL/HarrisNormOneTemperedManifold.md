# The matrix manifold of the full norm-one group

The placewise matrix units determine a real similitude point, since a
similitude's multiplier is determined by its algebra coordinate. The closed
real matrix realization retains the multiplier as a separate unit. On the
norm-one group it takes the two possible values \(1,-1\). For any closed
subset of that group, its matrix image is the union of the pullbacks of the
closed realization along the two constant-multiplier sections. This gives
the closed embedding into the matrix units and the topological group
isomorphism onto its image.

The closed-subgroup theorem supplies exponential charts on this image.
A locally smooth extension in the real algebra coordinates restricts to a
smooth function in the charts. Along each translated exponential, the
matrix inclusion followed by the coordinate map is smooth. The local
extension agrees with the restricted function near each point of this
parametrization.
Conversely, an exponential chart extends locally to ambient matrices by
left multiplication by the inverse of the chart centre, followed by the
local logarithm and the linear projection onto the Lie subspace. Composing
a smooth function in exponential coordinates with this extension gives the
local ambient extensions used by `IsSmoothOnNormOne`.

The group isomorphism pulls these charts back to the original norm-one
group. The chart transitions agree with those of the matrix image. In
corresponding charts the isomorphism is the identity on the chart target,
so it is smooth in both directions. Smooth multiplication and inversion
transport through this isomorphism, and `IsSmoothOnNormOne` agrees with
manifold smoothness on the original group.
