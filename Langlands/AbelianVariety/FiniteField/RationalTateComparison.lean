import Langlands.AbelianVariety.FiniteField.TateTheoremProof
import Langlands.AbelianVariety.FiniteField.TateMixedSurjectivity

/-! # Rational Tate comparison over a finite field -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

universe u

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.Tate.PrimeAdic IsAbelianVariety

variable {k : Type u} [Field k] [Finite k]
variable (A B : Over (Spec (.of k)))
variable [GrpObj A] [GrpObj B] [IsAbelianVariety A] [IsAbelianVariety B]
variable (ℓ : ℕ) [Fact ℓ.Prime]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Over a finite field, every rational Frobenius intertwiner is in
the image of the scalar-extended rational Tate map. -/
theorem rationalTateHomFrobenius_le_range_extendRationalTateHomMap
    (hℓ : (ℓ : k) ≠ 0) :
    rationalTateHomFrobenius (toAbelianScheme A) (toAbelianScheme B) ℓ ≤
      (extendRationalTateHomMap (toAbelianScheme A) (toAbelianScheme B) ℓ).range := by
  obtain ⟨Φ, hΦ⟩ := tateTheorem k ℓ hℓ A B
  let T := Scheme.specAlgebraicClosure k
  let E := extendTateHomGal A B ℓ hℓ
  let M := extendRationalTateHomMap (toAbelianScheme A) (toAbelianScheme B) ℓ
  have hE (t : ℚ_[ℓ] ⊗[ℤ_[ℓ]] tateModuleHomGal ℓ A B) : (E t).1 ∈ M.range := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs =>
      rw [E.map_add, Submodule.coe_add]
      exact add_mem ht hs
    | tmul c g =>
      obtain ⟨s, rfl⟩ := Φ.surjective g
      induction s using TensorProduct.inductionOn with
      | add s t hs ht =>
        rw [Φ.map_add, TensorProduct.tmul_add, E.map_add, Submodule.coe_add]
        exact add_mem hs ht
      | tmul a f =>
        let u := homAbelianSchemeEquiv A B f
        have hi : (tateHomGalEquivLinearIntertwiners A B ℓ (Φ (1 ⊗ₜ[ℤ] f))).1 =
            map T ℓ u := by
          apply LinearMap.ext
          intro x
          have hmap := congrArg
            (fun m : tateModule ℓ A →ₗ[ℤ_[ℓ]] tateModule ℓ B =>
              (tateModuleEquiv B ℓ).symm (m (tateModuleEquiv A ℓ x))) (hΦ f)
          exact (tateHomGalEquivLinearIntertwiners_apply A B ℓ _ x).trans
            (hmap.trans ((tateModuleEquiv B ℓ).symm_apply_eq.mpr (tateModuleEquiv_map ℓ f x).symm))
        have ha : a ⊗ₜ[ℤ] f = a • ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] f) := by
          simp [TensorProduct.smul_tmul']
        have hEa : (E (c ⊗ₜ[ℤ_[ℓ]] Φ (a ⊗ₜ[ℤ] f))).1 =
            (c * algebraMap ℤ_[ℓ] ℚ_[ℓ] a) • rationalMap T ℓ u := by
          rw [extendTateHomGal_tmul, ha, map_smul, map_smul, Submodule.coe_smul,
            LinearMap.baseChange_smul, hi]
          change c • (a • rationalMap T ℓ u) = _
          rw [← algebraMap_smul ℚ_[ℓ] a, smul_smul]
        refine ⟨(c * algebraMap ℤ_[ℓ] ℚ_[ℓ] a) ⊗ₜ[ℚ] homToHom0 u, ?_⟩
        change ((rationalHomMap T ℓ).liftBaseChange ℚ_[ℓ])
          ((c * algebraMap ℤ_[ℓ] ℚ_[ℓ] a) ⊗ₜ[ℚ] homToHom0 u) = _
        rw [hEa, LinearMap.liftBaseChange_tmul]
        exact congrArg ((c * algebraMap ℤ_[ℓ] ℚ_[ℓ] a) • ·) (rationalHomMap_ofHom T ℓ u)
  intro f hf
  obtain ⟨t, ht⟩ := E.surjective ⟨f, hf⟩
  simpa only [ht] using hE t

end Langlands.AbelianVariety

namespace Langlands.AbelianScheme

open AbelianVariety Tate.PrimeAdic

variable {k : Type u} [Field k] [Finite k]
variable (A B : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Every scalar-extended rational homomorphism intertwines the
finite-field Frobenius endomorphisms on the rational Tate modules. -/
theorem range_extendRationalTateHomMap_le_rationalTateHomFrobenius :
    (extendRationalTateHomMap A B ℓ).range ≤ rationalTateHomFrobenius A B ℓ := by
  let T := Scheme.specAlgebraicClosure k
  let S := rationalTateHomFrobenius A B ℓ
  let M := extendRationalTateHomMap A B ℓ
  have hr (f : A ⟶ B) : rationalMap T ℓ f ∈ S := by
    have h : (rationalMap T ℓ f) ∘ₗ (rationalMap T ℓ (fieldFrobenius A).asHom) =
        (rationalMap T ℓ (fieldFrobenius B).asHom) ∘ₗ rationalMap T ℓ f := by
      rw [← rationalMap_comp, ← rationalMap_comp, fieldFrobenius_naturality]
    exact mem_linearIntertwiners_iff.mpr (LinearMap.congr_fun h)
  have h₀ (f : Hom0 A B) : rationalHomMap T ℓ f ∈ S := by
    induction f using TensorProduct.inductionOn with
    | add f g hf hg =>
      rw [_root_.map_add]
      exact S.add_mem hf hg
    | tmul a f =>
      have he : a ⊗ₜ[ℤ] f = a • Rationalization.ofHom f := by
        change a ⊗ₜ[ℤ] f = a • (1 ⊗ₜ[ℤ] f)
        simp [TensorProduct.smul_tmul']
      rw [he, map_smul, rationalHomMap_ofHom, ← algebraMap_smul ℚ_[ℓ] a]
      exact S.smul_mem _ (hr f)
  rintro f ⟨g, rfl⟩
  change M g ∈ S
  induction g using TensorProduct.inductionOn with
  | add g g' hg hg' =>
    rw [M.map_add]
    exact S.add_mem hg hg'
  | tmul c g =>
    change ((rationalHomMap T ℓ).liftBaseChange ℚ_[ℓ]) (c ⊗ₜ[ℚ] g) ∈ S
    rw [LinearMap.liftBaseChange_tmul]
    exact S.smul_mem c (h₀ g)

/-- The rational Tate comparison has image the full space of
Frobenius intertwiners. -/
def HasRationalTateFrobeniusRange : Prop :=
  (extendRationalTateHomMap A B ℓ).range = rationalTateHomFrobenius A B ℓ

/-- The rational Frobenius-intertwiner comparison holds at every prime
invertible in the finite field. -/
theorem hasRationalTateFrobeniusRange (hℓ : (ℓ : k) ≠ 0) :
    HasRationalTateFrobeniusRange A B ℓ := by
  let _ : IsAbelianVariety A.X :=
    (isAbelianVariety_iff_geometricallyConnected A.X).mpr
      ⟨A.proper, A.smooth, A.geometricallyConnected⟩
  let _ : IsAbelianVariety B.X :=
    (isAbelianVariety_iff_geometricallyConnected B.X).mpr
      ⟨B.proper, B.smooth, B.geometricallyConnected⟩
  exact le_antisymm (range_extendRationalTateHomMap_le_rationalTateHomFrobenius A B ℓ)
    (rationalTateHomFrobenius_le_range_extendRationalTateHomMap A.X B.X ℓ hℓ)

/-- The scalar-extended rational Tate map is injective over a finite
field at every prime invertible in that field. -/
theorem extendRationalTateHomMap_injective_of_finiteField (hℓ : (ℓ : k) ≠ 0) :
    Function.Injective (extendRationalTateHomMap A B ℓ) := by
  let _ : IsAbelianVariety A.X :=
    (isAbelianVariety_iff_geometricallyConnected A.X).mpr
      ⟨A.proper, A.smooth, A.geometricallyConnected⟩
  let _ : IsAbelianVariety B.X :=
    (isAbelianVariety_iff_geometricallyConnected B.X).mpr
      ⟨B.proper, B.smooth, B.geometricallyConnected⟩
  obtain ⟨hFree, hFinite⟩ := homFiniteFreeField k A B
  let _ : Module.Free ℤ (A ⟶ B) := hFree
  let _ : Module.Finite ℤ (A ⟶ B) := hFinite
  let e := homAbelianSchemeEquiv A.X B.X
  let _ : Module.Free ℤ (Hom A.X B.X) := Module.Free.of_equiv e.symm
  let _ : Module.Finite ℤ (Hom A.X B.X) := Module.Finite.equiv e.symm
  let _ : Module.Finite ℚ (Hom0 A B) :=
    inferInstanceAs (Module.Finite ℚ (ℚ ⊗[ℤ] (A ⟶ B)))
  let M := extendRationalTateHomMap A B ℓ
  obtain ⟨Φ, _⟩ := tateTheorem k ℓ hℓ A.X B.X
  have hrange : M.range = rationalTateHomFrobenius A B ℓ := hasRationalTateFrobeniusRange A B ℓ hℓ
  have hrankRange : Module.finrank ℚ_[ℓ] M.range = Module.finrank ℤ (A ⟶ B) := by
    rw [hrange, ← finrank_tateModuleHomGal_eq_finrank_rationalTateHomFrobenius A.X B.X ℓ hℓ,
      ← Φ.finrank_eq, Module.finrank_baseChange]
    exact e.finrank_eq
  have hrankDomain : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] Hom0 A B) = Module.finrank ℤ (A ⟶ B) := by
    rw [Module.finrank_baseChange]
    exact Module.finrank_baseChange
  have hs := LinearMap.finrank_range_add_finrank_ker M
  have hk : Module.finrank ℚ_[ℓ] M.ker = 0 := by omega
  have hsKer := (Module.finrank_eq_zero_iff_of_free ℚ_[ℓ] M.ker).mp hk
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val (hsKer.elim (⟨x, hx⟩ : M.ker) 0)

end Langlands.AbelianScheme
