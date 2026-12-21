import Langlands.Endoscopy.Weighted.PairedRootScaling
import Langlands.Endoscopy.Weighted.LeviCutSpaces

/-! # Transport of rational Levi cuts through a paired isogeny -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Submodule

variable {D A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ]
  {σ : Γ →* D.datum.Aut} {S : Set D.I}

open PairedCut in
/-- Invariance and root vanishing may be tested on a rational cocharacter. -/
theorem InvariantCut.rational_iff : InvariantCut σ S ↔
    ∃ y : D.YQ, (∀ g x, D.pairing ((σ g).weightEquiv.baseChange ℤ ℚ _ _ x) y = D.pairing x y) ∧
      ∀ i, i ∈ S ↔ D.pairing (ratMap D.X (D.datum.root i)) y = 0 := by
  constructor
  · rintro ⟨z, hz, hr⟩
    obtain ⟨y, rfl⟩ := D.datum.flip.toPerfPair.surjective z
    refine ⟨ratMap D.Y y, ?_, fun i => ?_⟩
    · intro g x
      obtain ⟨s, w, hs, hw⟩ := clear_multiple x
      apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hs : (s : ℚ) ≠ 0)
      have h (v : D.XQ) : (s : ℚ) * D.pairing v (ratMap D.Y y) =
          D.pairing ((s : ℚ) • v) (ratMap D.Y y) := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [h, h, ← map_smul _ (s : ℚ) x, hw]
      change D.pairing (ratMap D.X ((σ g).weightEquiv w)) _ = _
      rw [pairing_rat, pairing_rat]
      exact congrArg (fun n : ℤ => (n : ℚ)) (hz g w)
    · rw [pairing_rat, Int.cast_eq_zero]
      exact hr i
  · rintro ⟨y, hy, hr⟩
    obtain ⟨s, v, hs, hv⟩ := clear_multiple y
    have h (x) : (D.datum.toLinearMap x v : ℚ) = (s : ℚ) * D.pairing (ratMap D.X x) y := by
      rw [← pairing_rat, ← hv, map_smul, smul_eq_mul]
    refine ⟨D.datum.flip.toPerfPair v, fun g x => ?_, fun i => ?_⟩
    · change D.datum.toLinearMap ((σ g).weightEquiv x) v = D.datum.toLinearMap x v
      apply Int.cast_injective (α := ℚ)
      rw [h, h]
      exact congrArg ((s : ℚ) * ·) (hy g (ratMap D.X x))
    · change i ∈ S ↔ D.datum.toLinearMap (D.datum.root i) v = 0
      rw [← Int.cast_eq_zero (α := ℚ), h, mul_eq_zero_iff_left (Int.cast_ne_zero.mpr hs), hr]

namespace PairedCut

variable [Finite Γ] (ρ : CommonAction ψ Γ) {R : Set A.I}

/-- Invariant cuts correspond in both directions by preimage on signed roots. -/
theorem cut_iff : InvariantCut ρ.second (index ψ ⁻¹' R) ↔ InvariantCut ρ.first R := by
  rw [InvariantCut.rational_iff, InvariantCut.rational_iff, ψ.push.surjective.exists]
  apply exists_congr
  intro y
  constructor
  · rintro ⟨hy, hr⟩
    constructor
    · intro g x
      obtain ⟨x, rfl⟩ := ψ.pull.surjective x
      rw [(ρ.compat g).2.2.1, ψ.transpose, ψ.transpose]
      exact hy g x
    · intro i
      obtain ⟨j, rfl⟩ := (index ψ).surjective i
      have hj := hr j
      rw [Set.mem_preimage, ← ψ.transpose, (scales ψ j).2, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_eq_zero_iff_left (scales ψ j).1.ne'] at hj
      exact hj
  · rintro ⟨hy, hr⟩
    constructor
    · intro g x
      rw [← ψ.transpose, ← ψ.transpose, ← (ρ.compat g).2.2.1, hy]
    · intro j
      rw [Set.mem_preimage, ← ψ.transpose, (scales ψ j).2, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_eq_zero_iff_left (scales ψ j).1.ne', hr]

omit [Finite Γ] in
private theorem mem_lines {V : Type*} [AddCommGroup V] [Module ℚ V]
    (e : D.XQ ≃ₗ[ℚ] V) (h : IsLevi D σ S) (i : D.I) :
    i ∈ S ↔ ℚ ∙ e (ratMap D.X (D.datum.root i)) ∈ (fun x => ℚ ∙ e x) '' D.roots S := by
  refine ⟨fun hi => ⟨_, ⟨i, hi, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, ⟨k, hk, rfl⟩, hki⟩
  obtain ⟨v, hv⟩ := h.1
  let f := (D.pairing.flip (ratMap D.Y v)).comp e.symm.toLinearMap
  have hz (j : D.I) : j ∈ S ↔ f (e (ratMap D.X (D.datum.root j))) = 0 := by
    simp only [hv, Set.mem_ofPred_eq, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.flip_apply, pairing_rat, Int.cast_eq_zero]
  have ht : ℚ ∙ e (ratMap D.X (D.datum.root i)) ≤ LinearMap.ker f := by
    rw [← hki, span_singleton_le_iff_mem]
    exact (hz k).mp hk
  exact (hz i).mpr (ht (mem_span_singleton_self _))

variable {ρ}

/-- Any preassigned pair has exactly the second root set obtained by transport. -/
theorem second (M : LeviPair ρ) : M.second = index ψ ⁻¹' M.first := by
  ext j
  rw [Set.mem_preimage, mem_lines ψ.pull M.levi₂, M.roots, (scales ψ j).2,
    span_singleton_smul_eq (IsUnit.mk0 _ (scales ψ j).1.ne')]
  exact (mem_lines (LinearEquiv.refl ℚ A.XQ) M.levi₁ (index ψ j)).symm

/-- The paired Levi defined by any first-side invariant cut. -/
def pair (ρ : CommonAction ψ Γ) (h : InvariantCut ρ.first R) : LeviPair ρ where
  first := R
  second := index ψ ⁻¹' R
  levi₁ := h.levi
  levi₂ := ((cut_iff ρ).mpr h).levi
  roots := by
    unfold CarriesLines BasedDatum.roots
    rw [Set.image_image, Set.image_image]
    conv_rhs => rw [← Set.image_preimage_eq R (index ψ).surjective, Set.image_image]
    apply Set.image_congr
    intro j _
    simp only [Function.comp_apply]
    rw [(scales ψ j).2, span_singleton_smul_eq (IsUnit.mk0 _ (scales ψ j).1.ne')]
  coroots := by
    unfold CarriesLines BasedDatum.coroots
    rw [Set.image_image, Set.image_image]
    conv_lhs => rw [← Set.image_preimage_eq R (index ψ).surjective, Set.image_image]
    apply Set.image_congr
    intro j _
    simp only [Function.comp_apply, push_coroot (scales ψ j),
      span_singleton_smul_eq (IsUnit.mk0 _ (scales ψ j).1.ne')]

theorem pair_base (M : LeviPair ρ) (h : InvariantCut ρ.first M.first) : pair ρ h = M := by
  have he := second M
  cases M
  dsimp at he
  subst_vars
  rfl

end PairedCut
end Langlands.Endoscopy.Weighted
