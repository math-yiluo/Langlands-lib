import Langlands.Analysis.TracePairingBound
import Langlands.Analysis.OperatorTraceOrthogonalCompression

/-! # A uniform bound for finite families of compressed trace pairings -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped InnerProductSpace

namespace Langlands.Analysis.OperatorIdeals.HasTracePairingBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →L[ℂ] H} {c : ℝ} (h : HasTracePairingBound S c)

/-- Continuous functional obtained by inserting a trace-class operator. -/
def pairing : (H →L[ℂ] H) →L[ℂ] ℂ := by
  let L : (H →L[ℂ] H) →ₗ[ℂ] ℂ := {
    toFun := fun T => operatorTrace (T ∘L S)
    map_add' := fun X Y => operatorTrace_add _ _ (isTraceClass_postcomp S X h.1)
      (isTraceClass_postcomp S Y h.1)
    map_smul' := fun a X => operatorTrace_smul a _ (isTraceClass_postcomp S X h.1) }
  exact L.mkContinuous c fun T => (h.2.2 T).trans_eq (mul_comm _ _)

@[simp] theorem pairing_apply (T : H →L[ℂ] H) : h.pairing T = operatorTrace (T ∘L S) := rfl

theorem pairing_compression (U : Submodule ℂ H) [CompleteSpace U] (T : U →L[ℂ] U) :
    h.pairing (U.subtypeL ∘L (T ∘L U.orthogonalProjectionOnto)) =
      operatorTrace (T ∘L orthogonalCompression U S) := by
  let R := T ∘L U.orthogonalProjectionOnto
  exact (operatorTraceCyclicity H H S (U.subtypeL ∘L R) (ContinuousLinearMap.id ℂ H) h.1).2.2.trans
    (operatorTraceCyclicity H U S R U.subtypeL h.1).2.2.symm

variable {J : Type*} (W : J → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
  (ho : Pairwise fun i j => W i ⟂ W j)

include ho in
omit [CompleteSpace H] in
theorem norm_sum_blocks_le (s : Finset J) (T : ∀ i, W i →L[ℂ] W i) {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ i ∈ s, ‖T i‖ ≤ b) :
    ‖∑ i ∈ s, (W i).subtypeL ∘L (T i ∘L (W i).orthogonalProjectionOnto)‖ ≤ b := by
  have hor := orthogonalFamily_iff_pairwise.mpr ho
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
  let v := fun i => (W i).orthogonalProjectionOnto x
  let y := ∑ i ∈ s, (W i).starProjection x
  have he : ‖y‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := hor.norm_sum v s
  have hy : (⟪y,x⟫_ℂ).re = ‖y‖ ^ 2 := by
    rw [he, show y = _ from rfl, sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => (W i).re_inner_starProjection_eq_normSq x
  have hs : ∑ i ∈ s, ‖v i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← he]
    have hn := sq_nonneg ‖y - x‖
    rw [norm_sub_sq (𝕜 := ℂ)] at hn
    change 0 ≤ ‖y‖ ^ 2 - 2 * (⟪y,x⟫_ℂ).re + ‖x‖ ^ 2 at hn
    linarith
  rw [sum_apply]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (hor.norm_sum (fun i => T i (v i)) s).trans_le ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg b))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((T i).le_of_opNorm_le (ht i hi) _) 2

private theorem exists_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u * z = ↑‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  refine ⟨↑‖z‖ / z, ?_, div_mul_cancel₀ _ hz⟩
  simp [div_self, hz]

include ho h in
/-- The sum of absolute traces over any finite family of orthogonal blocks
has the same upper bound as one trace pairing on the ambient space. -/
theorem sum_norm_compression_le (s : Finset J) (T : ∀ i, W i →L[ℂ] W i) {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ i ∈ s, ‖T i‖ ≤ b) :
    ∑ i ∈ s, ‖operatorTrace (T i ∘L orthogonalCompression (W i) S)‖ ≤ b * c := by
  let z := fun i => operatorTrace (T i ∘L orthogonalCompression (W i) S)
  choose u hu he using fun i => exists_phase (z i)
  let R := fun i => u i • T i
  let X := fun i => (W i).subtypeL ∘L (R i ∘L (W i).orthogonalProjectionOnto)
  have hX : ‖∑ i ∈ s, X i‖ ≤ b := by
    refine norm_sum_blocks_le W ho s R hb fun i hi => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
    change ‖u i • (T i x)‖ ≤ _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans
      ((T i).le_of_opNorm_le (ht i hi) x)
  have hz (i : J) : h.pairing (X i) = ↑‖z i‖ := by
    have hc := (operatorTrace_orthogonalCompression_add (W i) S h.1).1
    exact (h.pairing_compression (W i) (R i)).trans
      ((operatorTrace_smul (u i) _ (isTraceClass_postcomp _ (T i) hc)).trans (he i))
  have heq : h.pairing (∑ i ∈ s, X i) = ↑(∑ i ∈ s, ‖z i‖) := by
    rw [map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hz i
  have hle : ‖h.pairing (∑ i ∈ s, X i)‖ ≤ b * c :=
    (h.2.2 _).trans (mul_le_mul_of_nonneg_right hX h.2.1)
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
  exact hle

end Langlands.Analysis.OperatorIdeals.HasTracePairingBound
