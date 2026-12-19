# Topology of a group preserving a pairing

`pairingIsometryGL` views the base-linear automorphisms preserving a
pairing $P:X\times X\to D$ as invertible endomorphisms. The topology on
`pairingIsometries R P` is induced from the units of the endomorphism ring
with its module topology. This extends the construction for triples in
`HermitianUnitaryTopology` to a general pairing, with the Borel measurable
space for this topology.

For a finite free $X$ over a topological commutative ring $R$, this is a
topological group. In the module topology on $X$, evaluation at each vector
is continuous. Conversely, `continuous_pairingIsometry_hom` proves that a
homomorphism from a topological group is continuous if its evaluations
are continuous. Indeed, reconstruction of endomorphisms from the images of
a finite basis is continuous by linearity, and the inverse evaluations
are obtained by inverting the argument.

If $D$ is Hausdorff and $P$ is continuous, the image is closed because it
is the intersection over all $x,y$ of the equalities
$P(gx,gy)=P(x,y)$. With $R$ Hausdorff and locally compact this gives local
compactness of the isometry group. Hausdorffness and second countability
separately pass from $R$ to the group by finite free coordinates and the
embedding of the units into a product.
