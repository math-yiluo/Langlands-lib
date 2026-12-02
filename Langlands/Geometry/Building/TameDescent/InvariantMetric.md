# Building metrics invariant under finite semilinear actions

`KPBuildingAssignment.IsAvailableFor.finiteActionMetricRealization`
constructs a metric realization of the reduced building in a valid
assignment. It is invariant under a finite group acting by affine
building automorphisms that are semilinear for the rational-point action.
`KPBuildingAssignment.exists_galoisInvariantMetric` applies the result
to the finite Galois action in Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), Theorem 12.9.2.

Start with the complete root metric of §4.2 and send a building point to
its tuple of images under the finite group, equipped with the \(\ell^2\)
product metric. The identity coordinate makes the map injective. Each
coordinate action is Lipschitz for the root metric. Two points have a
common apartment, and semilinearity and rational-point isometries reduce
the bound to the operator norm of the affine map's linear part on the
base apartment. This continuity makes the orbit image a closed graph
over the identity coordinate, so the induced metric is complete.

An apartment midpoint maps to an NPC midpoint in each coordinate by
affineness. Summing the midpoint inequalities gives the product
inequality for the induced metric. Semilinearity gives invariance under
rational points, and right multiplication in the finite group permutes
the orbit coordinates. Openness of the original point stabilizers gives
continuity of rational-point orbits for this metric.
