# Proof of regularity on height slices

The theorem `restrictedSlice` proves `RestrictedSliceStatement` from the module
`RestrictedSlice`: given `CharacterTranslateStatement` and
`LevelSelectedTranslateEstimateStatement`, the restricted test
`restrictedAdelicTest L V finf fs` attached to a restricted level `L` has the six listed
properties.

## Compactness of the outside group

The private lemma `compactOutside` writes the outside group
`CanonicalSelectedTrace.outside L V` as the set of adelic points whose local components lie
in prescribed local sets: the singleton of the identity at every infinite place and at every
place of `V`, and `L v` at every other finite place. Each local set is compact, using the
first clause of `IsRestrictedLevel` for the sets `L v`. Each local set is contained in `L v`
at every finite place, so the uniform integrality clause of `IsRestrictedLevel` gives, for
each regular function, integrality on the local set at almost every finite place.
`isCompact_setOf_forall_atPlace_mem` then gives compactness.

## Regularity, integrability and the translate estimate

`restrictedSlice` converts the manifold smoothness of `finf` to smoothness on plots by
`InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff`. With the Schwartz–Bruhat conditions
on the local factors `fs v`, the three clauses of `IsRestrictedLevel` and the openness of
each `L v` let `isAdelicTestFunction_restrictedProduct` show that the restricted test is an
adelic test function. Continuity and compact support give Haar integrability.

The smooth height lift theorem `Slice.fourierRegular_of_adelicSmooth` gives
`Slice.FourierRegular` for the test: integrability of the Fourier transform of the split
test `B.splitTest f` in the height variable, and continuity of the split test at height zero
for almost every `g`. These two facts, with the integrability of the split test from
`Slice.integrable_splitTest`, are the hypotheses of `integrable_slice`, which gives
integrability of the slice `g ↦ B.splitTest f (g, 0)` at height zero.

Finally, `CharacterTranslateStatement` applied to `LevelSelectedTranslateEstimateStatement`
transfers the canonical translate estimate to the normalized action. Its inputs are the
character `B.ξ` with its continuity, its triviality on the norm one subgroup
(`Datum.normOne`), the infinitesimal character and coefficient of the label `s`, the
compactness of the groups `L v` and of the outside group, and the smoothness, compact
support and integrability already established. The selected subspace in its conclusion is
definitionally `mainSpace s L V B`.
