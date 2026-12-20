# The generic map of a split torus in the integral model

Take a local integral model $H$ of $G$ and a split torus mapping to its
base change to the integers of a splitting field $E$. Let $K/E$ be a
field extension. `LieIntegralChart.generic` sends a tuple of units in $K$
to $G(K)$ using the generic fibre of this morphism.

First `sectionOfUnits` uses the affine global section isomorphism and
`splitTorus.pointsEquiv` on the test scheme $\operatorname{Spec} K$ over
$E$. Postcomposition with the generic fibre gives points of $G_E$, which
`affinePointsBaseChangeMulEquiv` identifies with coefficient points of
$G$. For a tuple from $E$, `generic_extend` identifies the result with
extension of the `genericSplitTorusValue` over $E$. The proof uses
naturality of the global section isomorphism and of split torus points,
then compares the two compositions with the first pullback projection.

A basis $b_n$ of the ambient character lattice $M$ gives the coordinates
of a point of the ambient torus. For a cocharacter $m$ and $z\in E^\times$,
`incl_evaluate` identifies its geometric image with the extension of the
value at the tuple $(z^{m(b_n)})_n$. This follows from `generic_extend`
since the field inclusion preserves integer powers.

For a closed torus with equivariant generic point map,
`LieIntegralChart.integralPinning` applies this formula to the
[ambient pinning](LieAdjointTorus.md). It supplies the map, coordinates
and evaluation equality used in [integral descent](LieIntegralPinning.md).
The choice of the closed torus, its compatible basis and equivariance of
the generic point map are inputs.
