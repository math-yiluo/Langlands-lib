# Integral simple Weyl representatives for scaled root maps

In `KostantRootMaps p c` the pinned positive simple vector is $c_i$ times
its root map's tangent. When each $c_i$ is a unit in the field,
`KostantRootMaps.tangentPinning` precomposes the trivialization with
multiplication by $c_i^{-1}$. Thus `tangentPinning_vector` gives the actual
tangent, and `tangentMaps` uses the same positive and negative root maps
with coefficient one. In particular the rank one relation is unchanged.

`KostantRootMaps.weyl_mem` works over a local domain with fraction field
$k$, a reductive integral model, and a closed fibrewise maximal split torus
identified with the pinned generic torus. Assume the Weyl group order is
invertible in $k$. For a simple root $a$, assume $c_a$ is a unit already
over the ring and the pinned vector generates the lattice in its line.
The tangent generates the same lattice since multiplying a scalar by
$c_a^{-1}$ preserves and reflects integrality. The existence of $a$ and
the Weyl order condition imply $2\ne 0$ in $k$. Applying
`PinnedOrbit.kostantRootPoints_mem_integralPoints` with the tangent pinning
therefore gives integral points for both root maps at the required
parameters. Their product $x_{-a}(-1)x_a(1)x_{-a}(-1)$ gives the simple
Weyl point.

`LocalLieFamily.weyl_mem` applies this argument to the split model of a
`LocalLevi.ToralModel` over the valuation ring of the separable closure.
The residue field condition on the coefficients lifts to units in the
local ring and hence in the extended ring. The lattice assertion follows
from `LocalLevi.ToralModel.primitive` for an integral family. This is a
step toward integral diagonalization in the unit case of Halleck-Dubé,
Lemma 16.17(1), pp. 155–156. The change of pinning is an internal argument.
