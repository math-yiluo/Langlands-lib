# Sections over a separably closed point commute with extension of scalars to `ℚ̄_ℓ` (proof)

Module `Langlands.Sheaf.PointSectionsExtendScalarsProof`.

`Langlands.Sheaf.pointSectionsExtendScalars` has type
`Langlands.Sheaf.PointSectionsExtendScalarsStatement.{u}` (module
`Langlands.Sheaf.PointSectionsExtendScalarsStatement`): for a prime `ℓ`, a separably closed field
`k : Type u`, a finite extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ` and every `𝒪̲_E`-module object `M` on
`s_proét`, `s = Spec k`, the comparison
`pointSectionsExtendScalarsComparison ℓ k E : ℚ̄_ℓ ⊗_{𝒪_E} Γ(s, M) ⟶ Γ(s, ℚ̄_ℓ ⊗_{𝒪_E} M)`
of weil-conjectures is an isomorphism at `M`. No finiteness of `M` is assumed.

The helper declarations are in the namespace `Langlands.Sheaf.PointSectionsExtendScalarsProof`.
The proof uses the general criterion of the module `Langlands.Sheaf.UnitSectionsExtendScalars`.

## Statements

Section `Site`, for a scheme `X` and an object `T` of `X_proét`:

- `sectionsAt T`: the sections over `T` of abelian sheaves on `X_proét`, the composite of
  `sheafToPresheaf` and evaluation at `T`.
- `sectionsAtMonoidal hT`: if every covering sieve of `T` contains `𝟙 T` (`hT`), `sectionsAt T`
  is a monoidal functor through which evaluation at `T` of presheaves factors along
  sheafification.
- `bijective_evalSection hT hTt Y`: if moreover `T` is final (`hTt`), then for every abelian sheaf
  `Y` the map `g ↦ g(1)` from `Hom(𝟙, Y)` to `Y(T)` is bijective.
- `bijective_tensorSectionsMap hT hTt Y Z`: under the same hypotheses,
  `Hom(𝟙, Y) ⊗_ℤ Hom(𝟙, Z) ⟶ Hom(𝟙, Y ⊗ Z)`, `g ⊗ h ↦ λ⁻¹ ≫ (g ⊗ h)`, is bijective.

Section `Point`:

- `integersToAlgCl ℓ k E`: the composite `𝒪̲_E,s ⟶ E̲_s ⟶ ℚ̲̄_ℓ,s` of
  `padicIntegersToPadicSubfield` and `padicSubfieldRingObjToPadicAlgCl`.
- `regularIso_inv_comp_map ℓ k E a`: under `ℚ̄_ℓ ⊗_{𝒪_E} 𝒪̲_E,s ≅ ℚ̲̄_ℓ,s`, the extension of
  scalars along `integersToAlgCl ℓ k E` sends the action of `a ∈ 𝒪_E` on the unit to the action
  of its image in `ℚ̄_ℓ`.

Final theorem: `Langlands.Sheaf.pointSectionsExtendScalars`.

## Proof

Site part (`X` a scheme, `T` an object of `X_proét` all of whose covering sieves contain `𝟙 T`).

1. Evaluation at `T` of abelian presheaves is strictly monoidal for the objectwise tensor
   product (`evaluationMonoidal`, identities as structure maps).
2. For a presheaf `P`, `P(T) ⟶ P⁺(T)` from `P` to its sheafification is bijective
   (`isIso_toSheafifyAt`, from weil-conjectures'
   `ProEtale.bijective_toSheafify_app_of_forall_id_mem`). So `sectionsAt T` lifts evaluation at
   `T` along sheafification (`liftingSectionsAt`), and
   `Localization.Monoidal.functorMonoidalOfComp` makes `sectionsAt T` monoidal
   (`sectionsAtMonoidal`). Its unit `ε` is `ℤ(T) ⟶ (Lℤ)(T)` for the sheafification `L` of the
   constant presheaf `ℤ`, followed by the identification `Lℤ ≅ 𝟙` (`η` of the monoidal functor
   `presheafToSheaf`) over `T` (`sectionsAtMonoidal_ε`).
3. If `T` is final, a morphism from the constant presheaf `ℤ` to a presheaf `P` is determined by,
   and may be prescribed by, the image of `1` over `T` (`app_const_eq`, `bijective_app_one`).
   The unit of abelian sheaves is identified with the sheafification of the constant presheaf
   `ℤ`. So, by the sheafification adjunction, `g ↦ g(1) ∈ Y(T)` is bijective on `Hom(𝟙, Y)`
   (`evalSection_eq`, `bijective_evalSection`).
4. `UnitSectionsExtendScalars.bijective_tensorSectionsMap`, applied to the monoidal functor
   `sectionsAt T`, gives `bijective_tensorSectionsMap`.

Point part, for `s = Spec k` and its final object `T = Scheme.ProEt.mk (𝟙 s)`
(`Scheme.ProEt.isTerminalMkId`):

5. Every covering sieve of `T` contains `𝟙 T` since `k` is separably closed
   (`Scheme.ProEt.id_mem_of_mem_topology_of_isSepClosed`), so step 4 gives the hypothesis `hμ`
   of the general criterion. The unit of abelian sheaves on `s_proét` is projective
   (`ProEtale.projective_tensorUnit_of_isSepClosed`).
6. The scalars of `ℚ̄_ℓ` act on the unit `ℚ̲̄_ℓ,s` through a bijection onto its endomorphisms
   (`bijective_pointUnitEndRingHom`), and every endomorphism of the unit `𝒪̲_E,s` is the action of
   a scalar of `𝒪_E` (`surjective_pointIntegersUnitEndRingHom`), both from weil-conjectures.
7. `regularIso_inv_comp_map`: a scalar `a` acts by the constant global section `a`. The image of
   this section along `integersToAlgCl` is the image along the two steps
   `𝒪̲_E ⟶ E̲ ⟶ ℚ̲̄_ℓ` (`Γ.map_hom`), which is the constant section of the image of `a` in `ℚ̄_ℓ`
   (`Γ.map_map_mapFunctor`, `Γ_map_padicIntegersConstRingHom`). Then
   `Mod.extendScalarsObjRegularIso_inv_comp_map` gives the compatibility.
8. `UnitSectionsExtendScalars.isIso_comparison_app` for `χ = integersToAlgCl ℓ k E` (steps 5–7)
   shows that the comparison for the one-step extension of scalars `Mod.extendScalars χ`, with
   `UnitSectionsExtendScalars.regularIso χ`, is an isomorphism at `M`.
9. The statement's comparison is the comparison for the two-step extension of scalars
   `pointModExtendScalars ℓ k E` with `pointModExtendScalarsUnitIso ℓ k E`
   (`pointSectionsExtendScalarsComparison` unfolds to `coyonedaSectionsExtendScalarsComparison`).
   The two extensions of scalars are isomorphic (`Mod.extendScalarsComp`), so
   `UnitSectionsExtendScalars.isIso_comparison_app_of_iso`, with
   `pointModExtendScalarsUnitIso_inv_comp_map` for the compatibility of the second
   identification, transfers step 8 to the statement.

In section `Point` the instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric` are erased locally. Through the imports they are
visible here and would equip the condensed abelian groups with a monoidal structure other than
`Sheaf.monoidalCategory`, the one with respect to which weil-conjectures states that
`upperStarFromPoint` is monoidal and defines the scalar actions unfolded in step 7.

## Provenance

The argument is the one recorded in the statement's page: every pro-étale cover of the final
object of `(Spec k)_proét` splits, so the sections over it are exact and monoidal and commute
with the coequalizer of tensor products that defines an extension of scalars. Here exactness is
used in the form "the unit is projective", and monoidality in the form `hμ`.
