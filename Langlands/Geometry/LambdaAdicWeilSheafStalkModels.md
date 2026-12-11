# The stalk Frobenius of a Weil sheaf in the two models of ℓ-adic sheaves

The package weil-conjectures has two models of `ℓ`-adic sheaves on a scheme `T`: `AdicSheaf ℓ T`,
and module objects over the condensed ring `ℚ̲̄_ℓ`, related by the equivalence
`adicSheafEquivCondensedMod ℓ T`. The module `Langlands.Geometry.LambdaAdicWeilSheafStalkModels`
compares the pullback of global sections in the two models, and computes the Frobenius of the
package's stalk `WeilSheaf.stalkAt` on global sections. It is used by
`Langlands.Geometry.LambdaAdicWeilSheafStalkFrobenius`.

## The two models

A morphism `v : ℚ̄_ℓ ⟶ s^* A` of `ℓ`-adic sheaves, for `s : S ⟶ T`, gives a global section
`condensedSectionOfAdicSection s A v` of the pullback of the module object of `A` (package), and
a global section `stalkSection v` of the pullback of the underlying sheaf of `A`.

- `condensedSectionOfAdicSection_comp_adicUpperStarComp_hom`: compatibility with the
  composition isomorphisms of pullbacks.
- `adicUpperStarCompCondensedModIso_inv_app_comp_map_adicUpperStarIsoLowerStarInv_hom_app`:
  for an isomorphism `e`, the comparison of the pullbacks along `e.hom` followed by
  `e^* ≅ (e⁻¹)_*` of `ℓ`-adic sheaves is `e^* ≅ (e⁻¹)_*` of module objects followed by the
  comparison of the pushforwards (from the package's `adicUpperStarCompCondensedModIso_inv_of_iso`).
- `condensedSectionOfAdicSection_frobenius`: let `σ ≫ s = s ≫ e.hom` with `e` an automorphism
  of `T`, and `φ : (e⁻¹)_* A ⟶ B`. The condensed section of `v` pulled back along `σ`
  (`adicUpperStarSectionMap`), followed by `(s ≫ e.hom)^* A ≅ s^* e^* A` and `s^*` of
  `e^* A ≅ (e⁻¹)_* A ⟶ B`, is the pullback of the condensed section of `v` along `σ`
  (`upperStarSectionMap`) followed by the same composite of module objects. The proof uses the
  package's `condensedSectionOfAdicSection_adicUpperStarSectionMap`.
- `condensedSectionOfAdicSection_frobenius_of_eq`: the same for a module object `M` with an
  equation `M = (module object of A)`, the identifications written as `eqToHom`.

## Global sections and the stalk Frobenius

- `stalkElement v` is `stalkSection v` as an element of the `ℚ̄_ℓ`-vector space of global sections
  of `s^* G`. It is bijective (`bijective_stalkElement`, from the package's
  `bijective_globalSectionOfModHom`), additive and `ℚ̄_ℓ`-linear (`stalkElement_add`,
  `stalkElement_comp_smul`).
- The package defines the Frobenius of the stalk `F.stalkAt s m hs` of a Weil sheaf `F`, for
  `s ≫ Frᵐ = σᵐ ≫ s`, as the composite
  `Γ(s^* F) ≅ Γ(σᵐ^* s^* F) ≅ Γ((σᵐ ≫ s)^* F) = Γ((s ≫ Frᵐ)^* F) ≅ Γ(s^* Frᵐ^* F) ≅ Γ(s^* (Fr⁻ᵐ)_* F) ≅ Γ(s^* F)`.
  `frobeniusShapeIso` is this composite for arbitrary functors; `frobeniusShapeIso_hom_apply`
  evaluates it on an element in three steps, and `stalkAt_frobenius_eq_linearEquivOfIso` says
  that the Frobenius of `F.stalkAt s m hs` is this composite (by `rfl`).
- `stalkSection_upperStarComp_inv`, `stalkSection_eqToHom`, `stalkSection_frobeniusIso`: the
  three steps on `stalkSection v`, using the package's description of the pullback of global
  sections (`map_upperStarComp_inv_globalSectionsToUpperStar`,
  `map_upperStarCongr_globalSectionOfModHom`, `globalSectionOfModHom_comp_upperStarComp_hom_comp`,
  `eqToHom_globalSections_upperStar`, `globalSections_upperStar_eq`).
- `frobeniusShapeIso_hom_stalkSection` and `stalkAt_frobenius_stalkSection`: the Frobenius of
  `F.stalkAt s m hs` sends `stalkSection v` to `stalkSection` of
  `adicUpperStarSectionMap σᵐ s _ F v`, followed by `(s ≫ Frᵐ)^* F ≅ s^* (Frᵐ)^* F` and `s^*` of
  `(Frᵐ)^* F ≅ (Fr⁻ᵐ)_* F ≅ F` (`adicUpperStarIsoLowerStarInv`, `F.frobeniusPowIso m`).
