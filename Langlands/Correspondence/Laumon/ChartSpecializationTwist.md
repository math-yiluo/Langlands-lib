# Specialization maps and twists by dualizable complexes

The module `Langlands.Correspondence.Laumon.ChartSpecializationTwist` shows that tensoring with
a dualizable complex and shifting preserve the invertibility of specialization maps, first for
the nearby-cycles models `NearbyCyclesModel` of the Weil conjectures package and then for the
specialization maps `chartSpecialization` of the strict charts of
`Langlands.Correspondence.Laumon.NearbySpecialization`. This is the derived-category form of the
classical fact that local acyclicity relative to a complex is preserved by tensoring with a
lisse sheaf, which Laumon uses in the proof of Proposition (2.3.2.1)(i) (1987, printed p. 160).

## Notation

A nearby-cycles model `M` has a total space `M.total` with inclusions `M.i` of the special fibre
and `M.j` of the geometric generic fibre, and a map `M.ε` from the geometric generic fibre to the
source `X`. For an identification `e : Lε^* T ≅ Lj^* W`, the specialization map
`M.twistSpecializationMap Λ e : Li^* W ⟶ Ψ(T)` is `Li^*` of the unit of the adjunction
`Lj^* ⊣ Rj_*` at `W`, followed by `Li^* Rj_*` of `e⁻¹`. `M.tensorMap Λ A B` is the lax tensor map
`Ψ(A) ⊗ Ψ(B) ⟶ Ψ(A ⊗ B)` of the nearby cycles.

## Abstract lemmas

For an adjunction `F ⊣ G` with `F : D ⥤ C`, functors `E : B ⥤ C` and `I : D ⥤ S`, and an
isomorphism `e : E T ≅ F W`, consider the map `I(η_W ≫ G e⁻¹)`.

- `map_unit_comp_map_inv_eq_comp` and `isIso_map_unit_comp_map_inv_iff`: changing `e` composes
  this map with the isomorphism `I G (e₁ ≫ e₂⁻¹)`, so whether it is an isomorphism does not
  depend on `e`.
- `unit_comp_map_tensorIso_inv`: when the categories are monoidal and `F`, `E` are monoidal, the
  map for the tensor product `μ_E⁻¹ ≫ (eA ⊗ eB) ≫ μ_F` is the tensor product of the maps for `eA`
  and `eB`, followed by the transpose of `δ_F ≫ (ε ⊗ ε)` (with `ε` the counit) and `G μ_E`. Both
  sides are transposes under the adjunction; the proof compares them through the naturality of
  the adjunction bijection and of `δ_F` and the triangle identities.
- `μ_comp_map_unit_comp_map_tensorIso_inv`: applying a lax monoidal `I`, the lax tensor map of
  `I` followed by the map for the tensor product equals the tensor product of the maps for `eA`
  and `eB`, followed by the lax tensor map of `I` and `I` of the map above.

## Nearby-cycles models

- `isIso_twistSpecializationMap_iff`: whether `M.twistSpecializationMap Λ e` is an isomorphism
  does not depend on `e`; this is `isIso_map_unit_comp_map_inv_iff` for the adjunction
  `Lj^* ⊣ Rj_*`, `E = Lε^*` and `I = Li^*`.
- `tensorMap_twistSpecializationMap`: the lax tensor map of `Li^*` followed by the
  specialization map of the tensor product of `eA` and `eB` is the tensor product of the two
  specialization maps followed by `M.tensorMap Λ A B`; this is
  `μ_comp_map_unit_comp_map_tensorIso_inv`, and the right-hand composite is the definition of
  `M.tensorMap`.
- `isIso_twistSpecializationMap_tensor`: if the specialization map of `eA` is an isomorphism and
  `WB` is dualizable, then the specialization map of every identification
  `Lε^*(A ⊗ B) ≅ Lj^*(WA ⊗ WB)` is an isomorphism. By the independence of `e` one may use the
  tensor product of `eA` and `eB`. The tensor product of the two specialization maps factors as
  the specialization map of `eA` tensored with the identity of `Li^* WB`, followed by the
  identity of `Ψ(A)` tensored with the specialization map of `eB`. The latter, followed by
  `M.tensorMap`, is an isomorphism for dualizable `WB`
  (`NearbyCyclesModel.isIso_whiskerLeft_twistSpecializationMap_comp_tensorMap`), and the lax
  tensor map of `Li^*` is an isomorphism since `Li^*` is monoidal.
- `isIso_twistSpecializationMap_shift`: if the specialization map of `e : Lε^* T ≅ Lj^* W` is an
  isomorphism, so is the specialization map of every identification
  `Lε^*(T[n]) ≅ Lj^*(W[n])`. For the identification built from `e` and the shift-commutation
  isomorphisms, the shift of the specialization map of `e` is the specialization map of the new
  identification composed with isomorphisms (`NearbyCyclesModel.twistSpecializationMap_shift_comp`).

## Strict charts

`chartSpecialization Λ f K` is the specialization map of the model `traitNearbyModel ι f` for the
identification `Lε^* K ≅ Lj^* K` that comes from `ε = j ≫ id`.

- `isIso_chartSpecialization_tensor`: if `chartSpecialization Λ f K₁` is an isomorphism and `K₂`
  is dualizable, then `chartSpecialization Λ f (K₁ ⊗ K₂)` is an isomorphism.
- `isIso_chartSpecialization_shift`: if `chartSpecialization Λ f K` is an isomorphism, so is
  `chartSpecialization Λ f (K[n])` for every integer `n`.
