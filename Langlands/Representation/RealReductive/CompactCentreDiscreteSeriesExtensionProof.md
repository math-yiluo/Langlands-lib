# Extending discrete series through a compact central product

The product of the derived action with the central character is trivial
on the covering kernel. Each kernel pair has inverse coordinates in the
ambient group. The derived coordinate is central and its scalar is the
value of the character on the inverse torus coordinate, so the two
scalars cancel. `finiteCentralProductAction` descends the product action
continuously to the same Hilbert space.

Evaluation at a pair with one coordinate equal to the identity gives
the claimed actions of the two factors. The descended action is
irreducible because any of its closed invariant subspaces is invariant
for the derived action. The continuous character of the compact torus
has norm one, as follows from boundedness of its values on powers and
inverse powers. Thus the product action preserves the inner product.

The compact-finite vectors for the two actions agree by
`kFiniteVectors_restrict_eq`. On pulling a matrix coefficient back to
the product, its absolute value is the derived coefficient's absolute
value composed with the first projection. This projection pushes the
product measure to the derived measure because the torus measure has
mass one. The pushforward identity for multiplication then gives
square integrability on the ambient slice.

The product construction uses the compact central product in
Borel–Wallach (2000), II.5.4, printed p. 41.
