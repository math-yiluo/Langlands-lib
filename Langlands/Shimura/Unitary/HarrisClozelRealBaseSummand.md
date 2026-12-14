# The stable division summand over the totally real subfield

`divisionRealBaseRightAction` pulls the canonical bounded right action on the CM division quotient back along the inverse of `divisionRealBaseAdelicEquiv`. The Hilbert space and its measure stay fixed. The action preserves the inner product and has continuous orbits. Each subrepresentation remains invariant. Closed irreducibility is preserved since every element of the original adelic group acts through the regrouped one.

For a unique closed copy `T` stable up to equivalence under the involution, `divisionRealBaseSummand` equips its underlying subspace with a `RealBaseAction`. The twist is the restriction of the canonical twist isometry, hence preserves norms. An injective intertwiner at a CM finite place from an irreducible representation gives `OccursAt` for this action by cancellation of the two regrouping maps.

## Origin

This is a deduction from `twistImage_eq_of_uniqueClosedCopy` in `HarrisClozelStableSummand` and the restriction lemmas in `IsotypicTrace.RestrictAction`. Equality of the twist image with the subspace gives both well-definedness and surjectivity of the restricted operator. Its intertwining relation follows from `divisionCanonicalTwistIsometry_rightAction` by conjugating the adelic involution through the regrouping equivalence.
