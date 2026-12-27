# Independence of one summand in central projection

Arthur, *A stable trace formula I*, §2, pp. 27–30, (2.4)–(2.6), supplies the setting for central projection used in *A stable trace formula II*, §1, pp. 11–13, (1.4). This module proves a consequence of the representative quantifier in `RawInvariant.Projection`.

Fix a raw family satisfying that projection at a label, and assume `RationalComponentRatioStatement`. Two rows realizing the family, meeting the levels and representing the same simultaneous rational class at this label have equal `InvariantRow.mass`. Equality concerns the whole summand, including the normalization factors. The measures may differ.

`InvariantExpansion.replaceRow` uses `changeRows` to change just one index in a finite expansion. The two projection identities have the same left hand side. Splitting off the distinguished term and cancelling the sum over the remaining indices proves `mass_eq_of_projection`. For `RawInvariant.Projection.mass_eq`, take a realized expansion from the finiteness hypothesis. Coverage gives an index for the first row. Transitivity gives the same index for the second, so two applications of the single replacement argument suffice.
