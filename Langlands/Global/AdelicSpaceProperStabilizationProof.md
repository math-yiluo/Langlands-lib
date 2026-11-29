# Proof of compactness and stabilization for proper algebraic spaces

`Langlands.Global.adelicSpaceProperStabilization` proves the published
`Langlands.Global.AdelicSpaceProperStabilizationStatement.{u}` in an arbitrary
universe `u`, with no additional premise. This is the extension of
Proposition 4.4 to algebraic spaces in Brian Conrad, *Weil and Grothendieck
approaches to adelic points*, stated on printed p. 17 immediately before
Proposition 5.8. The function-field clause is
`curvePlaceSpaceProperStabilization`, with the finite constant field, the
compatible rational-function-field action and a nonempty finite set of places.
The number-field clause is `numberFieldSpaceProperStabilization`, for every
finite set of finite places, with the infinite factors in the full adele ring.
Both clauses use the original separated finite-type arithmetic model, its
actual stage maps and the unchanged spread topology.

## Implemented proof

The two clauses follow the same argument.

**Compactness.** Let `R` be the ring of `S`-integers and `Z` the algebraic
space represented by the identity of `Spec R`. The private lemmas
`base_isSeparated` and `base_finiteType` show that `Z` is separated and of
finite type over `R`. `restrictedBaseIso` identifies the generic fibre of
`Z` with the algebraic space `W` represented by the identity of the spectrum
of the global field. So `Z` is a separated finite-type model of `W`. Then
`adelicSpaceSpreadProperMap` applies to the structural morphism of `Y`, with
the models `X` and `Z`. The induced map from the adelic points of `Y` to those
of `W` is topologically proper. The private lemma `base_points_subsingleton`
uses `schemeRingPointsEquiv` and the terminal object `Over.mkIdTerminal`: the
points of `W` with values in any algebra form a subsingleton. In particular
the adelic points of `W` are compact. The preimage of this compact set is the
whole space, so the adelic points of `Y` are compact.

**Stabilization.** The spread homeomorphism
(`curvePlaceSpaceSpreadHomeomorph`, `numberFieldSpaceSpreadHomeomorph`)
carries compactness to the adelic points of the model `X`.
`adelicSpacePointTopology` gives a cover of these points by the images of the
stage maps, each of which is an open embedding. The stage transition
identities (`curve_stageMap_transition`, `numberField_stageMap_transition`)
show that these images grow with the level. The levels above `S` form a
directed set (`isDirected_levelIndex`). The private lemma
`exists_stage_homeomorph` applies Mathlib's `IsCompact.elim_directed_cover` to
this directed open cover of a compact space. It gives a level `T` whose stage
image is the whole space. Every level `U ≥ T` then has a surjective stage
map, and a surjective open embedding is a homeomorphism. Composing with the
spread homeomorphism gives the homeomorphism onto the adelic points of `Y`
that the statement asks for.
