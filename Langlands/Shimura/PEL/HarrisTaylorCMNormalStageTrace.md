# Trace maps for a normal inclusion of CM levels at the stages

`Langlands/Shimura/PEL/HarrisTaylorCMNormalStageTrace.lean`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

Let `V ≤ U` be small CM levels with `V` normal in `U`, `U / V = SmallCMResidualGroup D U V`
finite, and `e` an admissible exponent of the inclusion; let `ℓ` be the coefficient prime of `p`.
The published module `Langlands.Shimura.PEL.HarrisTaylorCMGeometricNormalTorsor` makes the
geometric level `X̄_V` a finite geometric étale torsor over `X̄_U` with group `U / V`
(`cmGeometricNormalEtaleAction_of_dominantCriterion` and
`cmGeometricNormalEtaleAction_isFiniteGeometricTorsor_of_dominantCriterion`, using the dominant
criterion for unramified étale maps from `Langlands.AlgebraicGeometry.DominantUnramifiedEtaleProof`).
This module applies the torsor trace with a reverse coefficient map
(`EtaleTorsorTrace.stageTrace`, `Langlands.Geometry.EtaleTorsorStageTrace`) with the geometric
reverse map of `Langlands.Shimura.PEL.HarrisTaylorCMNormalReverseGeometric`. At each torsion
stage `k` and in each degree `d` this gives a trace `H^d(X̄_V, W_k) ⟶ H^d(X̄_U, W_k)`, and the
module proves its two composites with the map of the inclusion `⟨V, e⟩ ⟶ ⟨U, 2e⟩` of scaled
levels: restriction followed by trace is `ℓ ^ e · |U / V|`, and trace followed by restriction is,
after multiplying by `ℓ ^ e`, `ℓ ^ e` times the sum over `U / V` of the maps of the inverse right
translations `⟨V, 0⟩ ⟶ ⟨V, e⟩` by chosen representatives. The traces are not claimed to be
natural in `k`; `Langlands.Shimura.PEL.HarrisTaylorCMLambdaNormalInvariants` passes to the limit
over `k` with `Langlands.CategoryTheory.StagewiseTrace`.

## Declarations

Scheme maps:

- `cmScaledGeometricGaloisSchemes_map_inclusion`, `cmScaledGeometricGaloisSchemes_map_normal`:
  the scheme maps of the arrows of the inclusion `⟨V, s⟩ ⟶ ⟨U, s + e⟩` and of the translation
  `⟨V, 0⟩ ⟶ ⟨V, e⟩` by `g ∈ U` (at a stage, with the trivial Galois element) are the maps of the
  geometric scheme tower `cmGeometricSchemeTower` on the corresponding transporters.
- `cmSchemeTower_map_inclusion_etale`: the map of the arithmetic tower `cmSchemeTower` on an
  inclusion of small CM levels is étale (an instance of `cmScaledSchemeDiagram_etale`).
- `cmGeometricNormalEtaleAction_proj`: the projection of the torsor is the geometric tower map of
  the inclusion; `cmGeometricNormalEtaleAction_deck_mk`: the deck transformation of the class of
  `g ∈ U` is the geometric tower map of `smallCMNormalInverseArrow D U V hVU g`. Both hold by
  definition.

Stagewise maps:

- `cmHarrisScaledStageConj … degree f`: for a morphism `f : X ⟶ Y` of scaled levels, the map of
  `f` on the inverse system of Galois actions on the stage cohomology
  (`cmHarrisScaledGaloisCohomologyAction`), read through the identifications
  `cmHarrisScaledStageNatIso` with the inverse systems `cmHarrisGeometricGaloisCohomologyAction`
  at the levels of `Y` and `X`. `cmHarrisScaledStageConj_eq` restates the definition.
- `cmHarrisScaledStageConj_app_hom`: at stage `k`, its underlying map is the geometric
  cohomological pullback `cohomologyPullbackWithCoefficients` along the scheme map of the arrow of
  `f`, with the coefficient map of that arrow in `cmHarrisScaledGeometricGaloisCoefficientDiagram`.

The trace (assuming a finite type structure on `U / V` and the derived categories of the stage
cohomology):

- An instance: sheaves on the total scheme of the torsor are sheaves on `X̄_V`, so they have the
  same `HasDerivedCategory` instance.
- `cmHarrisNormalStageTrace … U V hVU e he degree k`: the map
  `stageTrace (normalTorsor U V hVU) …` from the stage-`k` cohomology at `V` to that at `U`, with
  reverse coefficient map `cmHarrisGeometricReverseMap … hVU e e he k` into the inverse image of
  the coefficient sheaf at `(⟨U, e + e⟩, k)`.
- `cmHarrisScaledStageConj_inclusion_comp_trace`: the map of `cmScaledInclusion D ρ p hVU e e he`
  at stage `k` followed by the trace is `(ℓ ^ e * Fintype.card (U / V)) • 𝟙`.
- `cmHarrisNormalStageTrace_comp_inclusion`: `ℓ ^ e • (trace ≫ map of the inclusion at k) =
  ℓ ^ e • ∑ γ : U / V, (map of cmScaledNormalInverseArrow D ρ p U V hVU e he γ.out at k)`.

## Proofs

The scheme-map lemmas unfold the map of the index category (the Galois map of `1` followed by the
geometric tower map) and use `cmGeometricGaloisMap_app_one`. `cmHarrisScaledStageConj_app_hom`
combines `cmHarrisScaledStageNatIso_conj_app_hom` and `cmHarrisScaledGaloisCohomologyAction_map_hom`.

`cmHarrisScaledStageConj_inclusion_comp_trace`: after `cmHarrisScaledStageConj_app_hom`, this is
`EtaleTorsorTrace.pullback_stageTrace` with `A` the coefficient map of the inclusion arrow,
`δ` the geometric reverse map and `N = ℓ ^ e`, whose hypothesis `A ≫ δ = ℓ ^ e • 𝟙` is
`cmHarrisScaledGeometricGaloisCoefficientDiagram_map_reverse`; the projection of the torsor
agrees with the scheme map of the inclusion arrow by `cmScaledGeometricGaloisSchemes_map_inclusion`
and `cmGeometricNormalEtaleAction_proj`.

`cmHarrisNormalStageTrace_comp_inclusion`: `EtaleTorsorTrace.stageTrace_pullback` writes the
composite as a sum over `γ ∈ U / V` of pullbacks along the deck transformations. For each `γ`,
the deck transformation is the scheme map of the translation arrow by the representative
`γ.out` (`cmGeometricNormalEtaleAction_deck_mk`, `cmScaledGeometricGaloisSchemes_map_normal`,
`QuotientGroup.out_eq'`), it commutes with the projection (`deck_comp`), and
`EtaleTorsorTrace.stageTrace_summand_eq` with the deck identity
`cmHarrisScaledGeometricGaloisCoefficientDiagram_map_normal` identifies the summand, multiplied
by `ℓ ^ e`, with `ℓ ^ e` times the map of the translation at stage `k`
(`cmHarrisScaledStageConj_app_hom` again).
