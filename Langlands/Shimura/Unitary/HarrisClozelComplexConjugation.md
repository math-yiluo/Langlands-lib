# Conjugating the complex group action

For an irreducible continuous unitary representation `P` of the complex group,
`conjugatedComplexRep P` precomposes its action with entrywise complex
conjugation in `complexMatrixChart`. The Hilbert space stays fixed.
The map is continuous and involutive, so the pullback is continuous,
unitary and irreducible.

## Origin and construction

This is the change of complex embedding in the coordinates used by
`HarrisClozelComplexRealization`. The compact orbit comparison follows
the method of `ComplexGroupTwist`. Conjugating the matrix equation for
unitarity shows that conjugation maps the compact subgroup into itself.
Involutivity then identifies both compact orbits of every vector, giving
`complexFinite_conjugation` by equality of their spans.

The Lie homomorphism `complexFlip` interchanges the two matrix blocks.
`complexFlip_blockHom` computes its composite with either block inclusion.
On the complexification of a real tangent vector it gives the complexification
of the entrywise conjugate. Differentiating the conjugated curve entry by
entry verifies compatibility of the transported Lie action on compact-finite
vectors with the pullback group action.
