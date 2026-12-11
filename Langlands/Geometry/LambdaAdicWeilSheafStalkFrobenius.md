# The stalk Frobenius compatibility (S′) of Weil sheaf data

The module `Langlands.Geometry.LambdaAdicWeilSheafStalkFrobenius` proves
`StalkFrobeniusStatement` (module `Langlands.Geometry.LambdaAdicWeilSheafInputs`) by the theorem
`stalkFrobenius`. This is the step "(S′)" (Joint 4) of the note
[The λ-adic comparison and the Weil sheaves of weil-conjectures](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).

## Statement

Let `k` be a finite field, `k̄ = AlgebraicClosure k`, `X₀` a separated scheme of finite type over
`k`, `X̄` its geometric fibre with geometric Galois Frobenius `Fr`, `σ` the geometric Frobenius
of `k̄` (`specGeometricFrobenius k`), `ℓ ≠ char k` a prime, and `W : WeilSheafData X₀ D L` Weil
sheaf data of a lisse reduction system `L`, with Weil sheaf `F = W.weilSheaf`. For `j > 0`, a
lift `Fj` of the `j`-th Frobenius power (`hFj`), a geometric point `y` of `X̄` fixed by `Fj`, and
`hy : y ≫ Frʲ = σʲ ≫ y`, there is a `ℚ̄_ℓ`-linear isomorphism `e` from the derived stalk
`(proEtaleStalk ℓ y 0).obj (derivedCarrier F _)` to the carrier of the package's stalk
`F.stalkAt y j hy` with `e ∘ W.stalkOperator j Fj hFj y = (F.stalkAt y j hy).frobeniusEnd ∘ e`.

## The isomorphism

Let `M = condensedCarrier F` be the module object of `F` over `ℚ̲̄_ℓ`. The carrier of
`F.stalkAt y j hy` is the space of global sections of `y^* F`. The isomorphism `e` is the inverse
of `stalkGradedEquiv y F`, which sends the global section `stalkElement v` of a morphism
`v : ℚ̄_ℓ ⟶ y^* F` of `ℓ`-adic sheaves to `stalkGradedHom y F v`:

- `condensedSectionOfAdicSection y F v : 𝟙 ⟶ y^* M` is the corresponding global section of the
  module object (a bijection, `bijective_condensedSectionOfAdicSection`);
- `gradedSingleHom` sends a global section `w : 𝟙 ⟶ N` of a module object over the point to the
  element `𝟙⟦-0⟧ ≅ 𝟙 = 𝟙[0] ⟶ N[0]` of the degree zero graded piece `gradedHom ℓ k̄ (-0)` of
  `N[0]` (a bijection, `bijective_gradedSingleHom`);
- `leftDerivedUpperStarSingleIso` identifies `Ly^*(M[0])` with `(y^* M)[0]`.

The derived stalk of the derived carrier at `y` is, by definition, the degree zero graded piece
of `Ly^*(M[0])`. The maps are additive and `ℚ̄_ℓ`-linear (`stalkGradedHom_add`,
`stalkGradedHom_comp_smul`, `gradedSingleHom_smul`, with the scalars on the unit compared by
`pointScalar_asHom_comp_singleFunctor_map` and `scalarEndRingHom_eq_pointUnitEndRingHom`), so
`stalkGradedEquiv` is a linear isomorphism.

## The proof

Write `Ψ` for the endomorphism of `y^* M`

`y^* M = (y ≫ Fj)^* M ≅ y^* Fj^* M ⟶ y^* (Frʲ)^* M ⟶ y^* M`,

the last two maps being `y^*` of `fibreFrobeniusPullbackIso` and of `condensedFrobeniusPowIso`.
Let `v'` be the pullback of `v` along `σʲ` (`adicUpperStarSectionMap`) followed by `y^*` of
`(Frʲ)^* F ≅ (Fr⁻ʲ)_* F ≅ F` (`adicUpperStarIsoLowerStarInv` and `F.frobeniusPowIso j`).

1. `WeilSheafData.stalkOperator_eq_gradedHom_map` (module
   `Langlands.Geometry.LambdaAdicWeilSheafStalkOperator`): the stalk operator is the graded
   piece in degree zero of `Ψ` placed in degree zero, conjugated by
   `leftDerivedUpperStarSingleIso`.
2. `gradedHom_map_conj_stalkGradedHom`: this graded piece sends `stalkGradedHom v` to
   `stalkGradedHom v'` as soon as `condensedSectionOfAdicSection v ≫ Ψ` is the condensed section
   of `v'`. This uses `gradedHom_map_singleFunctor_map_gradedSingleHom`: on `gradedSingleHom w`,
   the graded piece of `g[0]` is `gradedSingleHom (w ≫ g)`.
3. `condensedSectionOfAdicSection_comp_frobenius`: the condensed section of `v` followed by `Ψ`
   is the condensed section of `v'`. Here `Ω` is any separably closed field, `σ` any
   endomorphism of `Spec Ω` with `F_Ω ≫ σ = 𝟙` for the absolute `|k|ʲ`-power Frobenius `F_Ω` of
   `Spec Ω` (for `k̄` and `σʲ` this is `iterateFrobenius_comp_specGeometricFrobenius_pow`), and
   `y` any point with `y = y ≫ Fj` and `y ≫ Frʲ = σ ≫ y`.
   - `fixedPoint_frobeniusPullback_condensedCarrier` (from `fixedPoint_frobeniusPullback`, module
     `Langlands.Geometry.LambdaAdicWeilSheafStalkGalois`): the maps of `Ψ` before `y^*` of
     `condensedFrobeniusPowIso`, that is `y^* M = (y ≫ Fj)^* M ≅ y^* Fj^* M` and `y^*` of
     `fibreFrobeniusPullbackIso`, compose to `τ⁻¹ : y^* M ⟶ σ^* y^* M` followed by
     `σ^* y^* M ≅ (σ ≫ y)^* M = (y ≫ Frʲ)^* M ≅ y^* (Frʲ)^* M`, where `τ : σ^* ≅ 𝟭` is
     `upperStarIsoIdOfIsSepClosed`.
   - `condensedSectionOfAdicSection_comp_galois`: since `τ⁻¹` at the unit is the unit comparison
     of `σ^*` (the package's `upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit`), the naturality of
     `τ⁻¹` turns the condensed section followed by these maps into its pullback along `σ`
     (`upperStarSectionMap`).
   - `condensedSectionOfAdicSection_frobeniusPow` (from the transfer lemma
     `condensedSectionOfAdicSection_frobenius`, module
     `Langlands.Geometry.LambdaAdicWeilSheafStalkModels`): that pullback followed by
     `(y ≫ Frʲ)^* M ≅ y^* (Frʲ)^* M` and `y^*` of `condensedFrobeniusPowIso` (unfolded by
     `condensedFrobeniusPowIso_hom_eq`) is the condensed section of `v'`.
4. `WeilSheafData.stalkOperator_stalkGradedHom` combines 1–3: the stalk operator sends
   `stalkGradedHom v` to `stalkGradedHom v'`.
5. `stalkAt_frobenius_stalkSection` (module `Langlands.Geometry.LambdaAdicWeilSheafStalkModels`):
   the Frobenius of `F.stalkAt y j hy` sends `stalkSection v` to `stalkSection v'`.

`stalkFrobenius`: every element of the derived stalk is `stalkGradedHom v` for some `v`
(`bijective_stalkGradedHom`). By 4 and `stalkGradedEquiv_stalkElement`,
`e (stalkOperator (stalkGradedHom v)) = stalkElement v'`, and by 5 this is
`frobeniusEnd (stalkElement v) = frobeniusEnd (e (stalkGradedHom v))`.

## Implementation notes

- The unit of module objects is never written in this module. The sections are those of
  `condensedSectionOfAdicSection`, whose type has the unit in the form of the package's
  statement about `τ` at the unit. A unit elaborated in a file importing the Library differs
  from it in proofs of instance arguments (the coequalizers of sheaves), and the kernel then
  unfolds `upperStarIsoIdOfIsSepClosed` to compare components of `τ`.
- For the same reason, results about the module object `(adicSheafEquivCondensedMod ℓ _).functor.obj H`
  are applied to `condensedCarrier F` through versions for a module object `M` with an equation
  to it (`condensedSectionOfAdicSection_comp_galois_of_eq`,
  `condensedSectionOfAdicSection_frobenius_of_eq`), instantiated with `rfl`.
- `condensedFrobeniusPowIso_eq` and `fibreFrobeniusPullbackIso_eq_iterateFrobenius` unfold the
  Library's isomorphisms at the level of isomorphisms (`rfl`); the fixed-point lemma takes the
  isomorphism `Fj^* ≅ Fr^*` as a variable with such an equation.
