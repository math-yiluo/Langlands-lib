# Root homomorphisms in a restriction of charts

`Chart.Restricts.pinMap` expresses the given subgroup inclusion in the
pinned frames. It conjugates by the subgroup chart element, applies the
base change of the inclusion, and undoes the ambient conjugation. On points
this recovers the original inclusion when the frames are restored. The
corresponding calculation for differentials and the restriction on Lie
coordinates show that each surviving raw root vector is preserved.

Character pullback on the common lattice defines a map from the ambient
torus to the subgroup torus. On points the restriction condition identifies
this map with the given lifting of torus points, since characters separate
points of the split torus. Density of rational points of the smooth torus
over the separably closed field makes this a commutative square of scheme
maps. Thus a torus-equivariant root map remains equivariant after composition
with the pinned inclusion, for the same character in the common lattice.

For a linked pair $x,y$ with positive tangent normalized by $v$, the bracket
of the normalized positive tangent and the negative tangent scaled by
$v^{-1}$ is the coroot tangent. Evaluating every character identifies the
latter with the chart's toral coroot. The scaled negative tangent is a
multiple of the chosen opposite root vector since the weight space has
dimension one. If the bracket of the chart vectors has coefficient $q$,
comparison of brackets forces the multiple to be $q^{-1}$. The coroot
vector used in this cancellation is nonzero since two is nonzero.
