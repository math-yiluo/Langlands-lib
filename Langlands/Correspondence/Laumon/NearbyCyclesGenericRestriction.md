# Specialization and the restriction of the generic fibre

Module `Langlands.Correspondence.Laumon.NearbyCyclesGenericRestriction`. It proves that
specialization maps of nearby-cycles models commute with the restriction of the geometric
generic fibre. [`NearbyGenericFibreSpecialization`](NearbyGenericFibreSpecialization.md) applies
it to the generic-fibre comparison of the strict charts.

## Setting

Let `N : NearbyCyclesModel X X'` be a weil-conjectures nearby-cycles model with nearby cycles
`Ψ_N = Li^* Rj_* Lε^*`, and let `g : G ⟶ N.generic`. Let `M` be the model with the total space,
special fibre and `i` of `N`, generic fibre `G`, `j_M = g ≫ j_N` and `ε_M = g ≫ ε_N`. Let
`φ : M ⟶ N` be a morphism of models over the identities of `X` and `X'` with `φ.total = 𝟙` and
`φ.generic = g`. Its pullback exchange `α_φ : L(𝟙)^* Ψ_N ⟶ Ψ_M L(𝟙)^*`, composed with the
identifications `I : L(𝟙)^* ≅ 𝟭` on `X'` and on `X`, is a comparison `Ψ_N A ⟶ Ψ_M A`.

## Results

- `twistSpecializationMap_comp_pullbackExchange_of_total_eq_id`: let `eN : Lε_N^* A ≅ Lj_N^* W`
  and `eM : Lε_M^* A ≅ Lj_M^* W` be identifications that correspond under `g`. That is, `eM` is
  `eN` pulled back along `g` and composed with the composition isomorphisms
  `L(g ≫ ε_N)^* ≅ Lg^* Lε_N^*` and `Lg^* Lj_N^* ≅ L(g ≫ j_N)^*`. Then the weil-conjectures
  specialization map `NearbyCyclesModel.twistSpecializationMap` of `N` at `eN`, followed by the
  comparison, is the specialization map of `M` at `eM`.
- `twistSpecializationMap_comp_pullbackExchange_of_total_eq_id_of_comp`: the case of the
  identifications `Lε^* A ≅ Lj^* Lp^* A ≅ Lj^* W` given by factorizations `ε_N = j_N ≫ p` and
  `ε_M = j_M ≫ p` and an isomorphism `v : Lp^* A ≅ W`.

The model `M` is an argument with an equation `hM : M = ⟨N.total, G, j, N.i, e⟩`. The
components of `φ`, the complex `W`, the maps `p`, `v` and the identification `eM` are related to
their expected forms by heterogeneous equalities. So the theorems apply to models, such as `algebraicTraitNearbyModel ι f`, that equal
this form without being syntactically of it.

## Proofs

The weil-conjectures lemma `NearbyCyclesModel.Hom.pullbackExchange_app_of_total_eq_id` describes
`α_φ(A)`. It is `Li^* Rj_{N*}` of the unit of `Lg^* ⊣ Rg_*` at `Lε_N^* A`, up to the
identifications `I`, the composition isomorphism `Rj_{N*} Rg_* ≅ R(g ≫ j_N)_*` and
`Lg^* Lε_N^* ≅ L(g ≫ ε_N)^*`. The specialization map at `e : Lε^* A ≅ Lj^* W` is `Li^*` of the unit of
`Lj^* ⊣ Rj_*` at `W` followed by `Rj_*(e⁻¹)`. `twistSpecialization_restriction_aux` is the
resulting diagram chase for adjunctions `Lj ⊣ Rj`, `Lg ⊣ Rg` and `Ljg ⊣ Rjg` with
`Ljg ≅ Lj ⋙ Lg`. It uses the description of the unit of the composite adjunction through the
conjugate isomorphism (Mathlib's `unit_conjugateEquiv`). The first theorem applies it after
`subst` of the equations of models.

For the variant, `comp_isoMap_aux` moves a composition isomorphism `F ≅ G₁ ⋙ G₂` past the image
of an isomorphism `v`. With the associativity of the composition isomorphisms
`leftDerivedUpperStarCompOfEq_hom_app_assoc` (module
`Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence`), this shows that the
identifications built from `ε = j ≫ p` correspond under `g`. The heterogeneous equalities are
turned into equations by `eq_of_heq` and substituted.
