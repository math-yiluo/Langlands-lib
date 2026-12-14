# Spherical fixed lines and transfer of characters

For an unramified chart of the Harris datum and a spherical base-change homomorphism, `transferCharacter` sends a character of the complex unitary Haar corner to a character on the rational linear Hecke algebra. It first applies the base-change homomorphism to a rational test, then evaluates `rationalCharacter` on the result.

## Origin and proof

The construction records the scalars used by `HasIntegratedBaseChangeScalars`. If the corner acts by the given character on the fixed space of a smooth unitary-group representation, `transferCharacter_integrated` gives the integrated action of each transferred standard test as its character value times the index-zero action. This follows from `rationalCharacter_integrated` and `unitaryStandardTest_zero` for any Haar normalization.

For an irreducible admissible representation, each of the two relevant fixed spaces has complex dimension at most one. On the unitary side we assume the CM field is unramified at the rational prime. The equivalence `LevelCorner.algEquiv` transports `unitaryHecke_mul_comm` to the Haar corner. When the fixed space is nonzero, `finrank_fixedVectors_eq_one_of_corner_comm` then gives dimension one. On the division side the assertion is local at a split place with a chosen matrix chart. The proof uses `finrank_fixedVectors_le_one_of_chart`, transporting the level and Haar measure to those for the general linear group, where `sphericalHeckeAlgebra_mul_comm` gives the required commutativity.
