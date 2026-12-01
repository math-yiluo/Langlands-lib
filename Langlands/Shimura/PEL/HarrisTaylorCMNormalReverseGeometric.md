# Reverse coefficient maps on the geometric CM levels

`Langlands/Shimura/PEL/HarrisTaylorCMNormalReverseGeometric.lean`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

Let `V ≤ U` be small CM levels, `e` an admissible exponent of the inclusion, and `ℓ` the
coefficient prime of `p`. The `λ`-adic cohomology of the published module
`Langlands.Shimura.PEL.HarrisTaylorCMScaledLambdaComparison` is built from the coefficient diagram
`cmHarrisScaledGeometricGaloisCoefficientDiagram` over the index category
`CMScaledGaloisIndex = ((CMScaledLevel)ᵒᵖ × ℕᵒᵖ) × SingleObj Galois` of scaled levels, torsion
stages and Galois elements: on the geometric level `X̄_V = S_V ×_F F̄` it carries the inverse
image of the stage-`k` coefficient sheaf. An index arrow `a : i ⟶ j` has the scheme map
`f = (cmScaledGeometricGaloisSchemes.map a).unop` from the scheme at `j` to the scheme at `i`, and
the coefficient map `f^* F_i ⟶ F_j`. Since the scaled levels enter through `ᵒᵖ`, a morphism of
scaled levels `⟨V, s⟩ ⟶ ⟨U, s + e⟩` gives an index arrow from the vertex of `⟨U, s + e⟩` to the
vertex of `⟨V, s⟩`. Below, "the arrow of" a morphism of scaled levels means this index arrow
(at a stage `k`, with the trivial Galois element). For the inclusion `V ≤ U` its scheme map is the
geometric level map `π : X̄_V ⟶ X̄_U` and its coefficient map is `A : π^* F_U ⟶ F_V`. This module
has three parts.

1. Level arrows. For `V` normal in `U` and `g ∈ U`, the inverse right translation by `g`
   (`smallCMNormalInverseArrow D U V hVU g : V ⟶ V`) followed by the inclusion `V ⟶ U` equals the
   inclusion followed by the inverse right translation by `g` on `U`. An admissible exponent of
   the inclusion is admissible for the translation on `V`, so the translation is a morphism
   `⟨V, 0⟩ ⟶ ⟨V, e⟩` of scaled levels.
2. The geometric reverse map `δ : F_V ⟶ π^* F_U`: the inverse image along the geometric
   projection of the reverse transport map of
   `Langlands.Shimura.PEL.HarrisTaylorCMNormalReverseTransport`. With the coefficient map
   `A : π^* F_U ⟶ F_V` of the arrow of the inclusion `⟨V, s⟩ ⟶ ⟨U, s + e⟩`, both composites
   `A ≫ δ` and `δ ≫ A` are `ℓ ^ e • 𝟙`.
3. The deck identity: the coefficient map of the translation arrow by `g` is, after multiplying
   by `ℓ ^ e`, the inverse image of `δ` followed by the canonical identification and `A`. This is
   the hypothesis `hB` of `EtaleTorsorTrace.stageTrace_summand_eq`, and it identifies the summands
   of the torsor trace with the maps of the translations on cohomology.

## Declarations

Level arrows:

- `smallCMSelfInverseArrow D U g : U ⟶ U`, the inverse right translation by `g ∈ U` on `U`;
  `smallCMSelfInverseArrow_element` (its element is `g⁻¹`), `smallCMSelfInverseArrow_mem`
  (the element lies in `U`).
- `smallCMNormalInverseArrow_comp_inclusion`: `smallCMNormalInverseArrow D U V hVU g ≫
  smallCMInclusion D hVU = smallCMInclusion D hVU ≫ smallCMSelfInverseArrow D U g`.
- `cmHarrisLatticeScaled_normalInverseArrow`: an admissible exponent `e` of the inclusion is
  admissible for `smallCMNormalInverseArrow D U V hVU g`.
- `cmScaledNormalInverseArrow D ρ p U V hVU e he g : ⟨V, 0⟩ ⟶ ⟨V, e⟩` and
  `cmScaledSelfInverseArrow D ρ p U s g : ⟨U, s⟩ ⟶ ⟨U, s⟩`, the corresponding morphisms of
  scaled levels.
- `cmScaledNormalInverseArrow_comp_inclusion`: the raise `⟨V, 0⟩ ⟶ ⟨V, e⟩`, followed by the
  inclusion `⟨V, e⟩ ⟶ ⟨U, 2e⟩` and the translation on `⟨U, 2e⟩`, equals the translation
  `⟨V, 0⟩ ⟶ ⟨V, e⟩` followed by the inclusion.

The geometric reverse map, for the arrow `inclusionArrow` of the index category given by
`cmScaledInclusion D ρ p hVU s e he` at stage `k` with the trivial Galois element:

- `cmHarrisGeometricReverseMap … hVU s e he k`: the inverse image along the geometric projection
  `X̄_V ⟶ S_V` of `cmHarrisReverseSheafMap` (composed with the identification of restriction with
  inverse image), followed by the inverse of the square comparison `squareInverseImageIso`. It
  goes from the coefficient sheaf at `(⟨V, s⟩, k)` to the inverse image of the coefficient sheaf
  at `(⟨U, s + e⟩, k)` along the geometric level map.
- `conj_map_comp_map_conj`, `map_conj_comp_conj_map`: for an additive functor `G`, an
  isomorphism `S : Z ≅ G X` and maps `f`, `g` with `f ≫ g = c • 𝟙` (respectively
  `g ≫ f = c • 𝟙`), the conjugates `S.hom ≫ G.map f` and `G.map g ≫ S.inv` compose to `c • 𝟙`
  in the same order.
- `cmHarrisScaledGeometricGaloisCoefficientDiagram_map_reverse`: the coefficient map of the
  inclusion arrow followed by `cmHarrisGeometricReverseMap` is `ℓ ^ e • 𝟙`.
- `cmHarrisGeometricReverseMap_map`: `cmHarrisGeometricReverseMap` followed by the coefficient map
  of the inclusion arrow is `ℓ ^ e • 𝟙`.

The deck identity, with `normalArrow`, `selfArrow` and `raiseArrow` the arrows of the index
category given by `cmScaledNormalInverseArrow`, `cmScaledSelfInverseArrow` and the raise
`⟨V, 0⟩ ⟶ ⟨V, e⟩` at stage `k` with the trivial Galois element:

- `cmScaledGaloisArrow_normal_comp_inclusion`: `selfArrow ≫ (inclusionArrow ≫ raiseArrow) =
  inclusionArrow ≫ normalArrow` (the arrows of the index category point in the opposite
  direction to the level morphisms).
- `cmHarrisScaledGeometricGaloisCoefficientDiagram_map_normal`: let `σ` be the scheme map of
  `normalArrow` and `π` that of the inclusion arrow `⟨V, e⟩ ⟶ ⟨U, 2e⟩`, with `hσ : σ ≫ π = π`.
  Then `ℓ ^ e • B = ℓ ^ e • (σ^* δ ≫ inverseImageComp ≫ inverseImageCongr hσ ≫ A)`, where `B` is
  the coefficient map of `normalArrow`, `δ = cmHarrisGeometricReverseMap … hVU e e he k` and `A`
  the coefficient map of the inclusion arrow.

## Proofs

`smallCMNormalInverseArrow_comp_inclusion` compares the translating elements: the element of the
inclusion transporter is `1`. `cmHarrisLatticeScaled_normalInverseArrow` composes the admissible
exponent `e` of the inclusion with the exponent `0` of the translation on `U` by an element of
`U` (`CMHarrisLatticeScaled.comp`, `cmHarrisLatticeScaled_zero_of_mem`), rewrites the composite
with `smallCMNormalInverseArrow_comp_inclusion`, and restricts to the lattice of `V` using
`harrisLattice_mono`.

The two composites of the geometric reverse map unfold the coefficient map of the inclusion arrow
with `cmHarrisScaledGeometricGaloisCoefficientDiagram_map_eq` (the square comparison followed by
the inverse image of the transport map). Both are then conjugates, by the square comparison
isomorphism and under the additive inverse image functor, of the two composites of the transport
map and `cmHarrisReverseSheafMap`, which are `ℓ ^ e • 𝟙` by `cmHarrisTransportSheafMap_reverse`
and `cmHarrisReverseSheafMap_transport`; `conj_map_comp_map_conj` and `map_conj_comp_conj_map`
conclude.

The deck identity applies `comp_eq_of_trivial_factors` of
`Langlands.Geometry.EtaleInverseImageTrivialFactors` to the composition laws of the coefficient
diagram for the three composites `inclusionArrow ≫ normalArrow`,
`selfArrow ≫ (inclusionArrow ≫ raiseArrow)` (rewritten with
`cmScaledGaloisArrow_normal_comp_inclusion` and `CoefficientDiagram.map_eq_of_eq`) and
`inclusionArrow ≫ raiseArrow`. The translation by `g ∈ U` on `U` and the raise on `V` keep the
level, so their scheme maps are identities (`cmSchemeTower_map_eq_id_of_mem`,
`cmGeometricSchemeTower_map_eq_id_of_mem`, `cmScaledGeometricGaloisSchemes_map_sameLevel`,
`cmGeometricGaloisMap_app_one`), and `cmHarrisScaledGeometricGaloisCoefficientDiagram_map_sameLevel`
computes their coefficient maps: the identity comparison for the translation (by
`cmHarrisTransportSheafMap_eq_of_mem`) and `ℓ ^ e` times it for the raise (by
`cmHarrisTransportSheafMap_raise`). This gives `σ^* A ≫ B = ℓ ^ e • (inverseImageComp ≫
inverseImageCongr ≫ A)`. Finally `ℓ ^ e • B = σ^*(ℓ ^ e • 𝟙) ≫ B`, and
`ℓ ^ e • 𝟙 = δ ≫ A` (`cmHarrisGeometricReverseMap_map`), so `ℓ ^ e • B = σ^* δ ≫ σ^* A ≫ B`,
which is the claim.
