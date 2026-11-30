# Change of coefficients, the identity pullback and nearby cycles

Module `Langlands.Correspondence.Laumon.NearbyCyclesExtendScalarsId`. Let `a : Λ ⟶ Λ'` be a
map of commutative condensed rings with `IsMonHom a`, and let
`T_a = L(Mod.extendScalars (coefficientMap a _))` be the derived extension of scalars on each
scheme. The module proves two facts about `T_a` that the coefficient part of the generic-fibre
comparison ([`NearbyGenericFibreCoefficients`](NearbyGenericFibreCoefficients.md)) uses.

## Results

- `derivedUpperStarExtendScalarsIso_id_hom_app_comp a X N`: the weil-conjectures (Pull)
  isomorphism `derivedUpperStarExtendScalarsIso a (𝟙 X) : L(𝟙)^* ⋙ T_a ≅ T_a ⋙ L(𝟙)^*` is
  compatible with the identifications `leftDerivedUpperStarId : L(𝟙)^* ≅ 𝟭`:
  `δ(N) ≫ I'(T_a N) = T_a(I(N))`.
- `extendScalarsComparison_naturality a M u`: the weil-conjectures comparison
  `NearbyCyclesModel.extendScalarsComparison a A : T_a Ψ_M A ⟶ Ψ_M (T_a A)` of a model `M` is
  natural in `A`.

## Proofs

The first result is the abstract `hom_app_comp_unit_eq_map_of_comp_aux`, for categories `C`,
`C'`, endofunctors `L`, `L₂`, `L'`, `L₂'`, a functor `T` and isomorphisms `I : L ≅ 𝟭`,
`I' : L' ≅ 𝟭`, `δ : L ⋙ T ≅ T ⋙ L'`, `c : L₂ ≅ L ⋙ L` and `c' : L₂' ≅ L' ⋙ L'`. Suppose that `δ`
is compatible with the composition isomorphisms through a transformation
`δ₂ : L₂ ⋙ T ⟶ T ⋙ L₂'`, that the left unit laws hold, and that `δ₂` agrees with `δ` under the
maps `L₂ ⟶ L` and `L₂' ⟶ L'` of the unit laws. Then `δ ≫ I'T = T(I)`. The proof cancels the
isomorphisms and uses naturality.

It is instantiated with `L = L(𝟙)^*`, `L₂ = L(𝟙 ≫ 𝟙)^*`, the composition isomorphisms
`leftDerivedUpperStarComp Λ (𝟙 X) (𝟙 X)` and `δ₂ = derivedUpperStarExtendScalarsIso a (𝟙 ≫ 𝟙)`.
The hypotheses are three weil-conjectures facts: the compatibility of the (Pull) isomorphisms
with composition, `derivedUpperStarExtendScalarsIsoCompCoherence`; the left unit law
`leftDerivedUpperStarComp_id_left_app`; and the transport of the (Pull) isomorphism along
`𝟙 ≫ 𝟙 = 𝟙`, `derivedUpperStarExtendScalarsIso_hom_app_eqToHom`.

The second result is the abstract `comparison_naturality_aux`. A comparison
`T_D Li Rj Lε ⟶ Li' Rj' Lε' T_A`, assembled from natural transformations for the three
functors, is natural. It is instantiated with the (Pull) isomorphisms of `i` and `ε` and the
weil-conjectures comparison `derivedUpperStarExtendScalarsPushHom a M.j` of `Rj_*`, which make
up `NearbyCyclesModel.extendScalarsComparison`.
