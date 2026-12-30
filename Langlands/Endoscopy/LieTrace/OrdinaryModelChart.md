# Cocharacter coordinates at a full Levi base point

A full Levi coordinate model with identity root datum equivalence has two
pinnings to consider. Write $K$ for the splitting field of the original
pinning and $\Omega$ for the chosen separable closure of the characteristic
zero local field $F$. The model uses a pinning over $\Omega$ and a field
isomorphism $\varphi : \Omega \simeq_F K$. These constructions are derived
from `FullLeviCoordinates`, `OrdinaryChart` and `OrdinaryToralChart` to
compare evaluations at the very same rational centralizer.

Take an ordinary chart $D$ at the family base $U.y(b)$ with parameter
transported from $X$ over $K$. If $m$ conjugates the original torus over
$\Omega$ to the model torus and $g$ is the diagonalizing element of $D$,
`CoordinateModel.diagonalizer` is $\varphi(m^{-1}g)$. The identity on
weights in the model gives the comparison of tangent vectors by
`vec_coordinates` and equivariance of `chartVector`. Naturality of the
adjoint action and cancellation of the inverse field maps prove that this
element carries the base vector to `vec A.pin X`. Extending its inverse
along $\varphi^{-1}$ gives $g^{-1}m$.

For any isomorphism $c$ from the centralizer torus over $K$ to the
original pinned torus induced by this diagonalizer, `cocharacters_eq`
sends $c^{-1}\circ\nu$ through extension to $\Omega$ and the inverse
cocharacter coordinates of $D$, recovering $\nu$. To see this,
`ConjugatesTori.tower_pairing` compares two conjugations related by scalar
extension. Evaluation on units over an infinite field suffices, and the
inclusion of the target torus is a monomorphism. Apply this comparison to
$c^{-1}$ and the composite conjugation by $g^{-1}m$. Pairing with the
characters of $D$ cancels its torus isomorphism. The coordinate model's
weight identity and scalar extension of the lattice pairing give the
original pairing, which determines the cocharacter by perfection.

When $K$ is an algebraic closure and $X$ is torally regular,
`diagonalizer_conjugates` obtains such a $c$ from the regular toral
stabilizer theorem. `toralChart` uses the given centralizer embedding
of $D$, the inverse diagonalizer and $c^{-1}$. Its coordinate condition
follows by evaluating the geometric tangent point on characters and
cancelling the inverse torus maps.
