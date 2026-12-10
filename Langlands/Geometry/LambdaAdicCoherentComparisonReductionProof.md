# Coherent realization data from the canonical pullback comparison

`coherentComparisonReduction` proves `CoherentComparisonReductionStatement`
(module `Langlands.Geometry.LambdaAdicCoherentComparisonInputs`). That
statement says that the four inputs `CanonicalPullbackIsIsoStatement`,
`CanonicalPullbackCoherentStatement`, `CanonicalCohomologyComparisonStatement`
and `CanonicalStalkComparisonStatement` imply `CoherentComparisonStatement`
(module `Langlands.Geometry.LambdaAdicComparisonInputs`).

## The proof

`isIso_realizationPullbackMap` turns the input on ambient maps into an
isomorphism of functors. Suppose every component of
`ambientPullbackMap P f.left` at a lisse system is an isomorphism. Then every
component of `realizationPullbackMap f hX hY hL` is an isomorphism, because
the inclusion of bounded constructible complexes is fully faithful and so
reflects isomorphisms, and the image of the component under the inclusion is
the ambient component. Hence `realizationPullbackMap f hX hY hL` is an
isomorphism of functors (`NatIso.isIso_of_isIso_app`).

`coherentComparison_of_canonical` proves `CoherentComparison P Ω` from the
four setting-level predicates. Given `hL : PreservesLisse 𝒪`,
`hU : LevelUnitsIso P Ω` and `hB : AmbientBounded P Ω`:

1. By `CanonicalPullbackIsIso` and `isIso_realizationPullbackMap`, each
   `realizationPullbackMap f (hB X) (hB Y) (hL f.left)` is an isomorphism.
2. The realization data `D` have `preservesLisse := hL`, `finiteLevel := hU`
   and `bounded := hB`. `pullbackIso f` is `asIso` of the canonical map from
   step 1. The equations `pullbackId` and `pullbackComp` are the two parts of
   `CanonicalPullbackCoherent`: `(pullbackIso f).hom` is the canonical map by
   definition, so the equations are those stated in that input.
3. `D.HasCanonicalPullback` holds by definition (`rfl`).
4. `CanonicalCohomologyComparison` and `CanonicalStalkComparison`, applied to
   `D`, give a `CohomologyComparison P D` and a `StalkComparison P D`. Their
   six fields are the six fields of `CohomologyStalkComparison P D`.

`coherentComparisonReduction` fixes a setting of
`CoherentComparisonStatement`. It forms the two instances on the
characteristic of \(\Omega\) by the same terms as the target and the inputs,
and applies `coherentComparison_of_canonical` to the four inputs in that
setting.
