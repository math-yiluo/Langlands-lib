# Unramified base change from equality of tuple characters

`splitCharacter` expresses a local division group corner character on the rational spherical algebra in a split matrix chart. This construction is injective. For a character respecting star, inversion of a spherical function gives complex conjugation of the character value.

`isUnramifiedBaseChange_of_tuple_eq` uses an unramified prime in the CM field, an unramified unitary chart and a spherical base change homomorphism. It assumes an irreducible admissible smooth unitary group representation, smooth division group representations at the completions, split transfers of the given linear local realizations to those representations, and nonzero fixed spaces for the indicated levels. Suppose the corner characters act by scalars on those fixed spaces and the transferred unitary tuple character equals the product of the split characters. Then the local realizations give unramified base change of the unitary group representation in this chart. The Haar measures can be chosen independently.

## Origin and proof

The split character is `chartCharacter` for `matrixMulEquiv`. The integral level corresponds to the spherical subgroup by `mem_integralOpenSubgroup_iff`, so the pullback results give injectivity and compatibility with inversion. The pulled back rational standard test is `splitStandardTest`, with the level indicator at index zero. Thus `chartCharacter_integrated` computes its action relative to index zero.

The criterion `isUnramifiedBaseChange_iff_integrated` reduces the conclusion to the fixed space assumptions and a common scalar for each standard test. Use `transferCharacter_integrated` for the unitary side. The identity `standard_value_of_tuple_eq` identifies that scalar with the split character value just computed, proving the criterion.
