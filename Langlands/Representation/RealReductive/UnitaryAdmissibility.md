# Admissibility of irreducible unitary actions

`complexMatrixRealization` uses the real regular matrix realization with
complex entries. The image is star-closed and polar by
`isStarPolar_range_complexMatrixHom`. Inverting the polar decomposition of
the inverse of an element gives its positive definite right quotient.
The preimage of the unitary subgroup is the Cartan fixed subgroup, since
the complexification map is injective and preserves the adjoint.

The isotypic polynomial identities for star-closed polar groups apply to
this realization. For a jointly continuous, irreducible unitary Hilbert
action, `isotypicPolynomialIdentityAdmissibility` gives finite-dimensional
isotypic spaces for the Cartan fixed subgroup. The compact isotypic
criterion `finiteIsotypicAdmissibility` then gives admissibility.
