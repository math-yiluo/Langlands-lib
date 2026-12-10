import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# A compact cutoff on row frames

A bump near the identity in the row Gram matrix gives a smooth compact cutoff
on full-rank rectangular matrices which is invariant under right unitary
multiplication.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace Langlands.GodementJacquet

variable {K : Type*} [RCLike K]

/-- The row Gram matrix of a rectangle. -/
def rectangularRowGram {b d : ℕ} (Y : Matrix (Fin b) (Fin d) K) :
    Matrix (Fin b) (Fin b) K :=
  Y * Yᴴ

private theorem contDiff_rectangularRowGram (b d : ℕ) :
    ContDiff ℝ ∞ (rectangularRowGram (K := K) (b := b) (d := d)) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  simp only [rectangularRowGram, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  apply ContDiff.sum
  intro k _
  apply (contDiff_apply_apply ℝ i k).mul
  change ContDiff ℝ ∞ (fun Y : Matrix (Fin b) (Fin d) K => RCLike.conjCLE (Y j k))
  exact (RCLike.conjCLE : K ≃L[ℝ] K).contDiff.comp (contDiff_apply_apply ℝ j k)

private theorem norm_entry_sq_le_rowGram {b d : ℕ} (Y : Matrix (Fin b) (Fin d) K)
    (i : Fin b) (j : Fin d) : ‖Y i j‖ ^ 2 ≤ ‖rectangularRowGram Y‖ := by
  calc
    ‖Y i j‖ ^ 2 ≤ ∑ k : Fin d, ‖Y i k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖Y i k‖) (Finset.mem_univ j)
    _ = RCLike.re (rectangularRowGram Y i i) := by
      simp [rectangularRowGram, Matrix.mul_apply, RCLike.star_def, RCLike.mul_conj]
    _ ≤ ‖rectangularRowGram Y i i‖ := RCLike.re_le_norm _
    _ ≤ ‖rectangularRowGram Y‖ := Matrix.norm_entry_le_entrywise_sup_norm _

/-- Existence of a nonnegative smooth right-unitary-invariant cutoff, equal to
one on orthonormal row frames and supported where the row Gram matrix is
invertible. -/
def RowGramCutoffFor (K : Type*) [RCLike K] : Prop :=
  ∀ (b d : ℕ), ∃ φ : Matrix (Fin b) (Fin d) K → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ Y, 0 ≤ φ Y) ∧
    (∀ Y, rectangularRowGram Y = 1 → φ Y = 1) ∧
    (∀ Y ∈ tsupport φ, IsUnit (rectangularRowGram Y)) ∧
    ∀ Y (k : Matrix (Fin d) (Fin d) K), k * kᴴ = 1 → φ (Y * k) = φ Y

theorem rowGramCutoff : RowGramCutoffFor K := by
  intro b d
  let M := Matrix (Fin b) (Fin b) K
  let R := Matrix (Fin b) (Fin d) K
  let gram : R → M := rectangularRowGram
  have hg : ContDiff ℝ ∞ gram := contDiff_rectangularRowGram b d
  have ho : IsOpen {A : M | A.det ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage continuous_id.matrix_det
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho (1 : M) (by simp)
  let β : ContDiffBump (1 : M) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let φ : R → ℝ := fun Y => β (gram Y)
  have hs : tsupport φ ⊆ gram ⁻¹' closedBall 1 β.rOut := by
    apply closure_minimal ?_ (isClosed_closedBall.preimage hg.continuous)
    intro Y hY
    have hβ : gram Y ∈ Function.support β := hY
    rw [β.support_eq] at hβ
    exact ball_subset_closedBall hβ
  let C := β.rOut + ‖(1 : M)‖
  have hC : 0 ≤ C := add_nonneg β.rOut_pos.le (norm_nonneg _)
  have hc : HasCompactSupport φ := by
    refine (isCompact_closedBall (0 : R) (C + 1)).of_isClosed_subset
      (isClosed_tsupport φ) ?_
    intro Y hY
    have hdist : ‖gram Y - 1‖ ≤ β.rOut := mem_closedBall_iff_norm.mp (hs hY)
    have hnorm : ‖gram Y‖ ≤ C := calc
      ‖gram Y‖ = ‖(gram Y - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖gram Y - 1‖ + ‖(1 : M)‖ := norm_add_le _ _
      _ ≤ C := add_le_add_left hdist _
    apply mem_closedBall_iff_norm.mpr
    rw [sub_zero]
    apply (Matrix.norm_le_iff (by linarith : 0 ≤ C + 1)).mpr
    intro i j
    have hij := (norm_entry_sq_le_rowGram Y i j).trans hnorm
    nlinarith [sq_nonneg (‖Y i j‖ - 1)]
  refine ⟨φ, β.contDiff.comp hg, hc, fun Y => β.nonneg, ?_, ?_, ?_⟩
  · intro Y hY
    change β (rectangularRowGram Y) = 1
    rw [hY]
    exact β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
  · intro Y hY
    have hsmall : gram Y ∈ ball 1 r := closedBall_subset_ball (show β.rOut < r by
      change r / 2 < r
      linarith) (hs hY)
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hball hsmall))
  · intro Y k hk
    have hgram : rectangularRowGram (Y * k) = rectangularRowGram Y := by
      simp only [rectangularRowGram, Matrix.conjTranspose_mul]
      calc
        Y * k * (kᴴ * Yᴴ) = Y * (k * kᴴ) * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = Y * Yᴴ := by rw [hk, Matrix.mul_one]
    exact congrArg (fun A : M => β A) hgram

end Langlands.GodementJacquet
