# Removing a regular section test by spherical projection

`KPTracePlace.removeSection` proves `RemoveSectionStatement`. Fix two integral auxiliary test pairs and varying matching pairs at a finite family of places. Let $L$ be an ordinary trace functional at one further place with `HasRegularProjection`. Assume `RegularTestComparison`, a summable comparison for these pairs and every regular matching test at the further place. The genuine terms and their natural weights are fixed across all tests. Then `RegularAuxiliaryComparison` holds.

## Proof

Insert the tests supplied by the regular projection and cancel their common nonzero factor. The resulting sums compare cell character sums for all strict weights. The multisets have a common size bound and the ordinary one is nonempty since it projects to one.

To justify projection of the sums, apply `integral_factor` to the two auxiliary pairs. Each genuine weight times the auxiliary traces equals the nonzero product of ordinary auxiliary traces times a natural number. On the varying places choose integral dominating pairs for the given tests. Dividing this second comparison by the ordinary auxiliary product gives integral genuine weights which are nonzero wherever the original genuine weights are nonzero. This suffices for `kpTraceSectionIsolation`.

Project at the distinguished tuple $z$. Each genuine weight acquires a natural multiplier, independent of the tests, and the ordinary weight is unchanged. `projectSection` gives this summable identity and the identity multiplied on both sides by the full Weyl character sum of $z$ at any strict weight. The latter has the form of `RegularAuxiliaryComparison` with degree one, common tuple $z$ and full Weyl multiset throughout. This common factor is inserted after projection. The original covering multisets only needed a size bound and integral projection.
