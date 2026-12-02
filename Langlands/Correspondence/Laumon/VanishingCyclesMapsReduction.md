# Maps on the vanishing cycles from functorial cones

The module `Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction` proves
`VanishingCyclesMapsReductionStatement` of
`Langlands.Correspondence.Laumon.VanishingCyclesFunctorialConeStatement` as the theorem
`vanishingCyclesMapsReduction`: if every strict chart has a `VanishingCyclesConeSystem` satisfying
`IsEquivariant` and `IsCoefficientCompatible` (`VanishingCyclesFunctorialConeStatement`), then every
strict chart has `S : VanishingCyclesMaps ι f` with `S.IsFunctorial`, `S.IsEquivariant` and
`S.IsCoefficientCompatible` (`VanishingCyclesMapsStatement`). Notation is that of the statement
module: `Φ(K)` is the third vertex of the chosen triangle `chartVanishingTriangle Λ f K`, and
`Φ'(K)` that of the functorial cone `S.cone Λ`.

## The construction

- By `chartVanishingTriangle_distinguished`, the chosen triangles
  `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` are distinguished triangles whose first morphisms are the
  components of `chartSpecializationNatTrans Λ f`. This is `chosenCoconeTriangle_distinguished`
  for `chartSpecialization Λ f K`, by definition of `chartVanishingTriangle`.
- `VanishingCyclesConeSystem.toMaps S : VanishingCyclesMaps ι f` transports the maps of `S`
  along the comparison isomorphisms `Φ(K) ≅ Φ'(K)` of `Langlands.CategoryTheory.FunctorialCone`:
  `map` is `FunctorialCone.transportMap`, `act Λ B σ hσ` is `FunctorialCone.transportHom` along
  `L(s_σ)^*` of `S.act Λ B σ hσ`, and `coeff a K` is `FunctorialCone.transportHom` along the
  derived extension of scalars `T_a` of `S.coeff a K`. The generic-fibre comparisons, which none
  of the three properties involves, are `0`.
- The instance `isTriangulated_leftDerivedExtendScalars_coefficientMap` records that `T_a` is
  triangulated (`Mod.isTriangulated_leftDerivedExtendScalars` for `coefficientMap a Y`), which is
  needed to map distinguished triangles by `T_a`.

## The proof

`toMaps_map`, `toMaps_act` and `toMaps_coeff` unfold `toMaps` (`rfl`). Each clause of the three
properties is then a transport lemma of `FunctorialCone` applied to the corresponding clause of
`S.IsEquivariant` or `S.IsCoefficientCompatible`:

- `toMaps_isFunctorial`: `exists_triangleHom_transportMap`, `transportMap_id`,
  `transportMap_comp`.
- `toMaps_act_triangle` and `toMaps_coeff_triangle`: `exists_mapTriangle_hom_transportHom`
  turns the morphism of cone triangles of clause 1 into a morphism of the chosen triangles with
  the same first two components and the transported third component.
- The unit law, `toMaps_act_one`, uses `toMaps_act_eq_of_eq_id`, which is
  `transportHom_leftDerivedUpperStarId`: after substituting `e : s_1 = 𝟙` it is
  `transportHom_eq_app` for the natural transformation `(leftDerivedUpperStarId Λ Y).hom`.
- The composition law, in `toMaps_isVanishingCyclesAction`, uses `toMaps_act_eq_app_comp_map_comp`
  (`transportHom_eq_app_comp_map_comp`), stated for an arbitrary natural transformation
  `η : L(s_τ)^* ⟶ L(s_σ')^* ⋙ L(s_σ)^*`. The clause of `S.IsEquivariant` is applied with
  `τ := σ * σ'` and `rfl`. The isomorphism `leftDerivedUpperStarCompOfEq Λ e` occurs in the goal and
  in the hypothesis; the tactic `generalize_app`, defined in the module, replaces each occurrence
  by a variable, the two variables are identified through their defining equations and `subst`,
  and the lemma is applied with `η` the variable. The tactic exists for kernel performance:
  the two occurrences differ only in nested proofs, and the kernel otherwise unfolds
  `leftDerivedUpperStarCompOfEq` (defined by `Eq.rec`) when comparing them. Its docstring explains
  why its proof term has the shape `(fun key => key t rfl) p`.
- `toMaps_act_naturality` and `toMaps_coeff_naturality`: `transportHom_naturality`.
- `toMaps_isIso_coeff`: in the morphism of distinguished cone triangles of clause 1 of
  `S.IsCoefficientCompatible`, the first component (the pullback isomorphism
  `derivedUpperStarExtendScalarsIso a i` at `K`) and, by hypothesis, the second
  (`chartNearbyCyclesCoefficientMap f a K`) are isomorphisms, so the third, `S.coeff a K`, is one
  (`isIso₃_of_isIso₁₂`); its transport is an isomorphism by `isIso_transportHom`.
- `toMaps_coeff_act`: `map_transportHom_comp_transportHom_comp_transportMap` with the natural
  transformation `(derivedUpperStarExtendScalarsIso a s_σ).hom`.
- `toMaps_coeff_trans`: `transportHom_comp_transportMap_eq_app_comp_map_comp` with the natural
  transformation `(coefficientChangeCompIso a b c hc _).hom`.

`toMaps_isEquivariant` and `toMaps_isCoefficientCompatible` assemble the clauses, and
`vanishingCyclesMapsReduction` applies them to the system given by the hypothesis.
Several theorems raise `maxHeartbeats` to `1000000` because their statements unfold large
derived-category terms.
