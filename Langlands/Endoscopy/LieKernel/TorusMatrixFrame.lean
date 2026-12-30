import Langlands.Endoscopy.LieKernel.TorusBlockProfile
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison

/-! # Diagonal coordinates and matrix height over the algebraic closure -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.TorusCutoff

open HarishChandraSchwartz Filter Topology Real Matrix
open scoped Matrix

universe u

/-- Use the same absolute value upstairs as in the definition of rational height. -/
theorem extend_abs (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ∃ a : AbsoluteValue (AlgebraicClosure F) ℝ, IsNonarchimedean a ∧
      ∀ x, a (algebraMap F (AlgebraicClosure F) x) = LocalField.residueNormalizedAbsoluteValue F x := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := spectralNorm.nontriviallyNormedField F (AlgebraicClosure F)
  obtain ⟨he, r, hr, he'⟩ := HarmonicAnalysis.haarAbsoluteValueComparison F
  let b := fun x : AlgebraicClosure F => ‖x‖ ^ r
  have hna : IsNonarchimedean b := by
    intro x y
    have hh : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := isNonarchimedean_spectralNorm x y
    rcases le_max_iff.mp hh with h|h
    · exact le_max_of_le_left (Real.rpow_le_rpow (norm_nonneg _) h hr.le)
    · exact le_max_of_le_right (Real.rpow_le_rpow (norm_nonneg _) h hr.le)
  let a : AbsoluteValue (AlgebraicClosure F) ℝ :=
    { toFun := b
      map_mul' := fun x y => by simp [b, Real.mul_rpow]
      nonneg' := fun _ => rpow_nonneg (norm_nonneg _) _
      eq_zero' := fun x => by
        by_cases hx : x = 0
        · simp [b,hx,zero_rpow hr.ne']
        · exact iff_of_false (rpow_pos_of_pos (norm_pos_iff.mpr hx) r).ne' hx
      add_le' := fun _ _ => hna.add_le (fun _ => rpow_nonneg (norm_nonneg _) _) }
  refine ⟨a,hna,fun x => ?_⟩
  change spectralNorm F (AlgebraicClosure F) (algebraMap F _ x) ^ r = _
  rw [spectralNorm_extends, ← he, he']

section Matrix

variable {E : Type*} [NormedField E] [IsUltrametricDist E]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {Γ : Type*} [Group Γ]

omit [DecidableEq I] in
theorem mulVec_bound (M : Matrix I I E) (w : I → E) : ‖M *ᵥ w‖ ≤ entryNorm M * ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (entryNorm_nonneg M) (norm_nonneg w))).mpr
  intro i
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (entryNorm_nonneg M) (norm_nonneg w)) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_entryNorm M i j) (norm_le_pi_norm w j) (norm_nonneg _)
    (entryNorm_nonneg _)

omit [Nonempty I] [IsUltrametricDist E] in
def matrixAction (R : Γ →* GL I E) : Γ →* Module.End E (I → E) where
  toFun g := (R g).val.mulVecLin
  map_one' := by rw [map_one, Units.val_one, Matrix.mulVecLin_one]; rfl
  map_mul' g f := by rw [map_mul, Units.val_mul, Matrix.mulVecLin_mul]; rfl

theorem matrix_small [TopologicalSpace Γ] (R : Γ →* GL I E)
    (hc : Continuous (fun g => (R g).val)) :
    ∀ᶠ g in 𝓝 (1 : Γ), Small (matrixAction R g) := by
  have hcont : Continuous (fun g => entryNorm ((R g).val - 1)) :=
    continuous_entryNorm.comp (hc.sub continuous_const)
  have h0 : entryNorm ((R 1).val - 1) < 1 := by
    rw [map_one, Units.val_one, sub_self]
    exact lt_of_le_of_lt (entryNorm_le (C := 0) (by simp)) zero_lt_one
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with g hg
  intro v hv
  change ‖(R g).val *ᵥ v - v‖ < ‖v‖
  have hl := mulVec_bound ((R g).val - 1) v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hl
  exact hl.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) hg)

theorem log_conj (Q M : GL I E) :
    log (glNorm (Q * M * Q⁻¹)) ≤ log (glNorm M) + 2 * log (glNorm Q) := by
  have h := Real.log_le_log (glNorm_pos _) ((glNorm_mul_le (Q * M) Q⁻¹).trans
    (mul_le_mul_of_nonneg_right (glNorm_mul_le Q M) (glNorm_nonneg _)))
  rw [glNorm_inv, log_mul (mul_pos (glNorm_pos _) (glNorm_pos _)).ne' (glNorm_pos _).ne',
    log_mul (glNorm_pos _).ne' (glNorm_pos _).ne'] at h
  linarith

omit [IsUltrametricDist E] in
theorem diagonal_bound {c : I → Eˣ} {M : GL I E} (hm : M.val = diagonal fun i => (c i : E))
    {B : ℝ} (hb : ∀ i, |log ‖(c i : E)‖| ≤ B) : glNorm M ≤ exp B := by
  have hi : (M⁻¹).val = diagonal (fun i => (c i : E)⁻¹) := by
    have he : M.val * diagonal (fun i => (c i : E)⁻¹) = 1 := by
      rw [hm, diagonal_mul_diagonal]
      simp
    exact left_inv_eq_right_inv (Units.inv_mul M) he
  apply glNorm_le
  · intro i j
    rw [hm, diagonal_apply]
    split
    · exact (log_le_iff_le_exp (norm_pos_iff.mpr (c i).ne_zero)).mp (abs_le.mp (hb i)).2
    · simpa using (exp_pos B).le
  · intro i j
    rw [hi, diagonal_apply]
    split
    · rw [norm_inv, ← log_le_iff_le_exp (inv_pos.mpr (norm_pos_iff.mpr (c i).ne_zero)), log_inv]
      linarith [(abs_le.mp (hb i)).1]
    · simpa using (exp_pos B).le

/-- A simultaneous diagonalization in one fixed basis supplies a frame. -/
theorem matrix_frame [TopologicalSpace Γ] (T : Subgroup Γ) (h : Γ → ℝ) (R : Γ →* GL I E)
    (hc : Continuous (fun g => (R g).val)) (hh : ∀ g, h g = log (glNorm (R g)))
    (Q : GL I E) (c : T → I → Eˣ)
    (hd : ∀ t : T, (Q * R t.val * Q⁻¹).val = diagonal (fun i => (c t i : E))) :
    ∃ A : Frame T h I E, ∀ᶠ k in 𝓝 (1 : Γ), Small (A.M k) := by
  let P := (MulAut.conj Q).toMonoidHom.comp R
  have he (g : Γ) : P g = Q * R g * Q⁻¹ := rfl
  have hp : Continuous (fun g => (P g).val) := by
    simp only [he, Units.val_mul]
    exact (continuous_const.mul hc).mul continuous_const
  refine ⟨⟨matrixAction P, fun t i => log ‖(c t i : E)‖, ?_,
    2 * log (glNorm Q) + 1, ?_, ?_, ?_⟩, matrix_small P hp⟩
  · intro t w i
    change ‖((P t.val).val *ᵥ w) i‖ = _
    rw [he, hd, mulVec_diagonal, norm_mul, exp_log (norm_pos_iff.mpr (c t i).ne_zero)]
  · linarith [Real.log_nonneg (one_le_glNorm Q)]
  · intro g w
    apply (mulVec_bound (P g).val w).trans
    refine mul_le_mul_of_nonneg_right ((le_max_left _ _ : entryNorm (P g).val ≤ glNorm (P g)).trans
      ?_) (norm_nonneg _)
    apply (log_le_iff_le_exp (glNorm_pos (P g))).mp
    rw [hh, he]
    linarith [log_conj Q (R g)]
  · intro t B hb
    have h1 := (log_le_iff_le_exp (glNorm_pos _)).mpr (diagonal_bound (hd t) hb)
    have h2 := log_conj Q⁻¹ (Q * R t.val * Q⁻¹)
    rw [inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, glNorm_inv] at h2
    rw [hh]
    linarith

end Matrix
end Langlands.Endoscopy.LieKernel.TorusCutoff
