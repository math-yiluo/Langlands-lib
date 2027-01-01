# Product comparison with rigidified Picard torsors

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.15.1,
pp. 85–86, gives a homeomorphism for the reduced local product with the
global Picard stack at an anisotropic geometric parameter. This module
derives a **conditional criterion** for that topological comparison.
It works with the residual action after local reduction and keeps the
geometric data used to model the reduction explicit.

## Input to the comparison

The base field $k$ is perfect and the test field $\Omega$ is an
algebraically closed extension. The curve is separated and smooth of
relative dimension one. The loop presentation uses finitely many closed
coordinate marks, a parameter, a reference Higgs object and local
sections for it. The acting group is affine, flat and locally of finite
presentation over the curve, the invariant map is affine, and the
commutative centralizer group is smooth and affine over the coefficient
space. The stabilizer evaluation gives a gerbe presentation on an open
containing the inverse image of the chosen regular open. The parameter
lies in that regular open away from the marks. Centralizer torsors on
the punctures have sections.

Let $W$ represent rigidified Picard torsors at a point of the curve.
A smooth affine group $N$ acts on a separated scheme $Y$ locally of
finite type over $\Omega$. A homomorphism from $N$ to the framed group
of $W$ supplies the gluing coordinate in `W.residualProduct`. A
`LoopQuotient` describes the reductions of local Picard and Springer
points to $N$ and $Y$. Forgetting the frame of the image of each
projected local Picard point must give a torsor isomorphic to its
loop gluing. The `ShiftQuotient` hypothesis of `ResidualGeometry`
concerns the combined shift by $N$ and changes of frame.

`LoopQuotient.ProductBounds` records a set of simultaneous local
corrections. At each mark a `LocalBound` gives a truncation meeting every
orbit and a proper scheme reaching its translates by projected
corrections. A morphism from the product of those schemes to $Y$ must
realize reduction on points. A family of unframed Picard torsors on a
proper scheme must reach every global torsor up to twisting by the
gluing of an allowed correction.

## Proof and scope

`ProductBounds.properFamily` applies `properFamilyOfLocal` to combine
the local and global families, using the torsor of frames in place of
a global choice of frame. `LoopQuotient.properDM` applies the smooth
quotient criterion to that family. The frame group is smooth affine by
pullback from the centralizer. The framed Picard scheme is smooth by
representation data and separated by `fieldSeparated`.

`GluingMap` consists of a morphism of stacks and the `AtField`
comparison. For `LoopQuotient.product_homeomorphism` this compares its
values on the geometric quotient objects with the loop product map in
the Higgs fibre and specifies compatibility for every diagonal arrow.
`QuotientPoints.isEquivalence` deduces an equivalence on the ground
field groupoids from this comparison. Assuming the Higgs fibre stack is
separated Deligne–Mumford and locally of finite type,
`properDMHomeomorphismStatement` now gives a homeomorphism on underlying
topological spaces and properness of the Higgs fibre stack. The result
also records properness and the Deligne–Mumford property of the source.

The criterion leaves the construction of the residual model of the
reduced local factors, the bounds, the smooth quotient and the compatible
morphism of stacks as inputs. It makes no assertion of an equivalence of
stacks or of a universal homeomorphism.
