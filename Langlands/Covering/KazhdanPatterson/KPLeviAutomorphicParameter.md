# Spherical parameters from an automorphic Levi summand

`KPTraceCoverData.HasAutomorphicLeviLine` describes a family of unramified
parameters outside a finite set in terms of the covered Levi quotient.
Fix `LeviQuotientData` for a block shape. The predicate asks for a closed
irreducible summand of the right translation representation with the
specified genuine character. At almost all finite places outside the set,
for each tame place datum and uniformizer, the localized induction must
realize the given parameter as in `HasLocalizedInduction`. The summand
must also contain a nonzero vector with a representative whose pullback
along the ordered quotient product has discrete slices. This last condition
means that, in each block, almost every slice represents a vector in the
closed span of the block's irreducible subrepresentations.

This is an internal specialization of `HasBlockSliceModel` to the quotient
constructed in `KPLeviQuotientData`. In particular the slice condition is
an explicit hypothesis. For a proper shape, `KPLeviParameter.of_automorphicLeviLine`
proves the parameter criterion under Mezo's Assumption 1, compactness of
the additive adelic quotient and bicontinuous field identifications of the
finite completions. Closedness gives completeness of the summand. Applying
`hasBlockSliceModel_of_quotient` to the given vector uses the measure-preserving
product to supply the equivariant map. Right translation preserves inner
products by `blockQuotientL2Action_inner`. These facts allow direct application
of `KPLeviParameter.of_blockSliceModel` with the genuine character and the
localized inductions.
