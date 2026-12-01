import Langlands.Correspondence.Laumon.CondensedArtinSchreierGalois
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelScalar
import WeilConjectures.CategoryTheory.ModuleObjects.ModuleGlobalSectionsMonoidalLinear
import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The trace of the Galois action on a stalk of a pulled-back Artin–Schreier sheaf

For `ℚ̲̄_ℓ`-coefficients in which `q = |k|` is invertible, a separably closed point
`x : Spec Ω ⟶ X'` fixed by `σ`, a trivialization `τ : σ^* ≅ 𝟭` normalized on the regular module
(its inverse at `Λ_P` followed by `condensedRegularPullbackIso` is the identity), and a module
object `M ≅ h'^* L_ψ` over `X'`, the categorical trace of the Galois action
`x^* M ⟶ σ^* x^* M ≅ x^* M` (`galoisUpperStarEnd`, formed with `τ`) is, under
`End (𝟙_) ≅ ℚ̄_ℓ`, the value `ψ(−c)`, where `σ` moves a root of `u^q − u = x ≫ h'` by `c`
(`endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd_artinSchreier`).
-/

noncomputable section

set_option quotPrecheck false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall
  CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
  ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

section Trace

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]

/-- An endomorphism conjugate, by an isomorphism with the unit, to an endomorphism `t` of the
unit has trace `t`. -/
theorem traceOrZero_eq_of_conj_tensorUnit {V : C} (T : V ⟶ V) (Θ : V ≅ 𝟙_ C)
    (t : End (𝟙_ C)) (h : Θ.inv ≫ T ≫ Θ.hom = t.asHom) : traceOrZero T = t := by
  rw [← traceOrZero_conj Θ T, h]
  let : HasRightDual (𝟙_ C) := ⟨𝟙_ C⟩
  rw [traceOrZero_eq_trace, trace_tensorUnit]

end Trace

section Galois

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The Galois action `x^* M ⟶ σ^* x^* M ≅ x^* M` is natural in the module object `M`. -/
theorem galoisUpperStarEnd_id_comp_map {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}}
    (σ : Spec (.of Ω) ⟶ Spec (.of Ω)) (x : Spec (.of Ω) ⟶ X) (h : σ ≫ x = x)
    (τ : (σ)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ≅ 𝟭 _)
    {M M' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)} (α : M ⟶ M') :
    galoisUpperStarEnd σ x h τ M (𝟙 M) ≫ (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map α =
      (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map α ≫ galoisUpperStarEnd σ x h τ M' (𝟙 M') := by
  have n1 := (CondensedRing.upperStarEqToIso (Profinite.padicAlgClRingObj ℓ) h).hom.naturality α
  have n2 := (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj ℓ) σ x).inv.naturality α
  have n3 := τ.inv.naturality ((x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map α)
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at n2 n3
  simp only [galoisUpperStarEnd, CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]
  rw [← n1, ← reassoc_of% n2, ← reassoc_of% n3]

end Galois

section ArtinSchreier

variable (k : Type u) [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]

set_option hygiene false in
local notation "𝔸" => AffineSpace PUnit.{u + 1} (Spec (CommRingCat.of k))
set_option hygiene false in
local notation "q" =>
  AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (CommRingCat.of k)) (Fintype.card k)
set_option hygiene false in
local notation "Λ" => Profinite.padicAlgClRingObj.{u} ℓ

/-- A natural isomorphism `τ : σ^* ≅ 𝟭` that is, at the unit, the inverse of the unit comparison
of `σ^*` is, at the regular module, inverse to the comparison `σ^* Λ ≅ Λ` of regular modules.
The coequalizers of sheaves, on which the monoidal structure of module objects depends, are an
explicit argument, so that the hypothesis may be given with any choice of them. -/
theorem upperStarIso_inv_app_regular_of_tensorUnit {P : Scheme.{u}} (σ : P ⟶ P)
    (τ : (σ)^*⟦Λ⟧ ≅ 𝟭 _) (p : HasCoequalizers (Sheaf (Scheme.ProEt.topology P) Ab.{u + 1}))
    (hτ : τ.inv.app 𝟙ₘ = (Functor.Monoidal.εIso (σ)^*⟦Λ⟧).hom) :
    τ.inv.app (Mod.regular (condensedRingObj Λ P)) ≫ (condensedRegularPullbackIso Λ σ).hom =
      𝟙 _ :=
  (congrArg (· ≫ (Functor.Monoidal.εIso (σ)^*⟦Λ⟧).inv) hτ).trans
    (Functor.Monoidal.εIso (σ)^*⟦Λ⟧).hom_inv_id

/-- **The trace of the Galois action on a stalk of `h'^* L_ψ`.** Let `ψ : k → ℚ̄_ℓ` be an
additive character, `L_ψ` the condensed Artin–Schreier sheaf of the character `ψ` with values
in the constants of `ℚ̲̄_ℓ`, `M ≅ h'^* L_ψ` a module object over `X'`, `x : Spec Ω ⟶ X'` a
separably closed point fixed by `σ` (`σ ≫ x = x`), `τ : σ^* ≅ 𝟭` inverse at the regular module
to the comparison `σ^* Λ ≅ Λ` (for instance by `upperStarIso_inv_app_regular_of_tensorUnit`), and
`w` a root of `u^q − u = x ≫ h'` with `σ ≫ w = w ≫ τ_c`. Then the
trace of the Galois action on `x^* M` is `ψ(−c)` under `End (𝟙_) ≅ ℚ̄_ℓ`. -/
theorem endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd_artinSchreier
    [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X' : Scheme.{u}}
    (σ : Spec (.of Ω) ⟶ Spec (.of Ω)) (x : Spec (.of Ω) ⟶ X') (h : σ ≫ x = x)
    (τ : (σ)^*⟦Λ⟧ ≅ 𝟭 _)
    (hτ : τ.inv.app (Mod.regular (condensedRingObj Λ (Spec (.of Ω)))) ≫
      (condensedRegularPullbackIso Λ σ).hom = 𝟙 _)
    (h' : X' ⟶ 𝔸) (w : Spec (.of Ω) ⟶ 𝔸) (hw : w ≫ q = x ≫ h') (c : k)
    (hc : σ ≫ w = w ≫ Etale.artinSchreierTranslation k c)
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X') Ab.{u + 1}) (condensedRingObj Λ X')}
    (α : M ≅ (CondensedRing.upperStar Λ h').obj (condensedArtinSchreierSheaf Λ k
      ((Profinite.PadicAlgCl.constRingHom.{u} ℓ).toMonoidHom.compAddChar ψ))) :
    CondensedRing.endTensorUnitRingEquiv ℓ Ω
      (traceOrZero (galoisUpperStarEnd σ x h τ M (𝟙 M))) = ψ (-c) := by
  set ψ' : AddChar k (MonObj.Γ Λ) := (Profinite.PadicAlgCl.constRingHom.{u} ℓ).toMonoidHom.compAddChar ψ
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint (Spec (.of Ω))) (R := Λ))
  set Θ₀ := condensedArtinSchreierPullbackChart Λ k ψ' x h' w hw
  let Θ : (x)^*⟦Λ⟧.obj M ≅ 𝟙_ _ := (x)^*⟦Λ⟧.mapIso α ≪≫ asIso Θ₀
  have key := condensedArtinSchreierGalois_comp_chart Λ k ψ' σ x h h' w hw c hc τ hτ
  have key' : galoisUpperStarEnd σ x h τ _ (𝟙 _) ≫ Θ₀ = ψ' (-c) • Θ₀ := by
    simpa only [galoisUpperStarEnd, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.assoc] using key
  have hT : Θ.inv ≫ galoisUpperStarEnd σ x h τ M (𝟙 M) ≫ Θ.hom =
      (Mod.regularEndRingHom (CondensedRing.constRingHom Λ (Profinite.PadicAlgCl.constRingHom ℓ)
        (Spec (.of Ω)) (ψ (-c)))).asHom := by
    refine Eq.trans ?_ (Mod.regularEndRingHom_eq_smul
      (MonObj.Γ.mapFunctor (upperStarFromPoint (Spec (.of Ω))) (R := Λ)) (ψ' (-c))).symm
    simp only [Θ, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, asIso_hom,
      asIso_inv, Category.assoc]
    rw [reassoc_of% galoisUpperStarEnd_id_comp_map σ x h τ α.hom, key', Linear.comp_smul,
      Linear.comp_smul, ← Functor.map_comp_assoc, α.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Linear.comp_smul, IsIso.inv_hom_id]
    rfl
  rw [traceOrZero_eq_of_conj_tensorUnit _ Θ _ hT]
  have hc' := endTensorUnitRingEquiv_adicSheafEquivCondensedMod_map_smul ℓ Ω (ψ (-c))
  rw [adicSheafEquivCondensedModUnitIso_inv_comp_map_smul_comp_hom] at hc'
  exact hc'

end ArtinSchreier

end Langlands.Henniart.Laumon
