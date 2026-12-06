# Admissibility across the Harris scalar cover

The scalar circles lie in the Harris compact subgroup because their matrices
commute with the signature matrix at the distinguished place.
`harrisDetOneProductCompact` is the pullback of that compact subgroup to the
determinant-one product.

For any subgroup containing all the scalar circles, the preimage under the
cover is the product of those circles and the determinant-one pullback.
Removing the scalar factor of a preimage point proves this assertion.
Restricting the open quotient to that preimage gives the subgroup cover
`harrisSignatureSubgroupCover`.

The theorem `isAdmissible_harrisDetOneProductRestrict_iff` compares the two
admissibility conditions for a bounded action with a continuous scalar
character. In one direction an intertwiner for the whole subgroup is also
an intertwiner on the pullback. In the other direction, twist a
finite-dimensional representation of the pullback by the scalar character.
Its intertwiners inject into the intertwiner space for the pullback of the
whole action along the subgroup cover. That space is finite-dimensional
by `finiteDimensional_intertwiningMap_of_isQuotientMap` and admissibility
of the whole action.

This is the product form of the comparison in `SignatureUnitaryCentralCoverAdmissibility`.
