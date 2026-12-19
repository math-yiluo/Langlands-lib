# Topology of the diagonal chart stabilizer equivalence

`IsDiagonalChart.planeHomeomorphism` promotes `planeEquiv` to a topological
group isomorphism. The base is a commutative topological ring, the algebra
with the adjoint involution has the module topology and is a topological
ring, and the coefficient algebra of the matrices is finite free over the
base. The stabilizer has the subspace topology from `pairingIsometries`.

For the forward map the proof uses `continuous_pairingIsometry_hom`. In
`planeCoordinates`, a fixed vector $(v,r)$ is sent to $(e(g)v,r)$ by
`planeEquiv_apply`, where $e$ is the matrix chart. The first component is
the restriction of a linear function of the algebra element. The change
of coordinates is linear too, so every evaluation is continuous.

For the inverse, evaluate at the vectors corresponding to $(v,0)$ and
project back to the first component. Using coordinate vectors for $v$
recovers every column of $e(g)$. Reconstruction from the columns followed
by $e^{-1}$ is linear and continuous. Inversion in the stabilizer gives
continuity of the inverse unit coordinate as well, which proves continuity
for the units topology.
