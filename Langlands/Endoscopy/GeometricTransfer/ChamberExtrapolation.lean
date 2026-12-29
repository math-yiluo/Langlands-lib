import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extrapolation weights for extension across a chamber wall -/

noncomputable section
open Filter Topology Finset
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ChamberExtension

/-- Nodes to the right of one with signed weights representing evaluation
at zero on all real polynomials. -/
structure Extrapolation where
  I : Type
  b : I → ℝ
  a : I → ℝ
  large : ∀ i, 1 < b i
  decay : ∀ k : ℕ, Summable fun i => ‖a i‖ * b i ^ k
  moment : ∀ k : ℕ, HasSum (fun i => b i ^ k * a i) (if k = 0 then 1 else 0)

namespace Extrapolation

private structure Block (n : ℕ) (y : ℝ) where
  b : Fin (n + 1) → ℝ
  a : Fin (n + 1) → ℝ
  large : ∀ i, 1 < b i
  small : ∀ k < n, ∑ i, ‖a i‖ * b i ^ k ≤ (1 / 2 : ℝ) ^ n
  moment : ∀ k ≤ n, ∑ i, b i ^ k * a i = if k = n then y else 0

private theorem finite_moments (n : ℕ) (y : ℝ) (v : Fin (n + 1) → ℝ)
    (hv : Function.Injective v) :
    ∃ a : Fin (n + 1) → ℝ, ∀ k : ℕ, k ≤ n →
      ∑ i, v i ^ k * a i = if k = n then y else 0 := by
  have hu : IsUnit (Matrix.vandermonde v) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hv
  obtain ⟨a, ha⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hu)
    (fun j => if j.val = n then y else 0)
  refine ⟨a, fun k hk => ?_⟩
  simpa only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, mul_comm] using
    congrFun ha ⟨k, Nat.lt_succ_of_le hk⟩

private theorem block_nonempty (n : ℕ) (y : ℝ) : Nonempty (Block n y) := by
  let v : Fin (n + 1) → ℝ := fun i => i.val + 2
  have hv : ∀ i, 1 < v i := fun i => by
    dsimp [v]
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  obtain ⟨a, ha⟩ := finite_moments n y v (by
    intro i j h
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h)))
  let C := ∑ i, ‖a i‖ * v i ^ n
  let ε := (1 / 2 : ℝ) ^ n
  have he : 0 < ε := by unfold ε; positivity
  let t := max 1 (C / ε)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  refine ⟨⟨fun i => t * v i, fun i => a i / t ^ n, fun i =>
    lt_of_lt_of_le (hv i) (le_mul_of_one_le_left (zero_lt_one.trans (hv i)).le ht), ?_, ?_⟩⟩
  · intro k hk
    calc
      _ ≤ ∑ i, (‖a i‖ * v i ^ n) / t := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_div, Real.norm_of_nonneg (pow_nonneg ht'.le n), mul_pow, div_mul_eq_mul_div]
        apply (div_le_div_iff₀ (pow_pos ht' n) ht').mpr
        have h1 := pow_le_pow_right₀ ht (show k + 1 ≤ n from hk)
        rw [pow_succ] at h1
        have h2 := pow_le_pow_right₀ (hv i).le hk.le
        calc
          _ = ‖a i‖ * v i ^ k * (t ^ k * t) := by ring
          _ ≤ _ := by
            have : 0 < v i := zero_lt_one.trans (hv i)
            gcongr
      _ ≤ ε := by
        rw [← sum_div, div_le_iff₀ ht', mul_comm]
        exact (div_le_iff₀ he).mp (le_max_right 1 (C / ε))
  · intro k hk
    simp only [mul_pow, ← mul_div_assoc, mul_assoc (t ^ k)]
    rw [← sum_div, ← mul_sum, ha k hk]
    split
    · subst k
      field_simp
    · simp

private def block (n : ℕ) (y : ℝ) : Block n y := Classical.choice (block_nonempty n y)

private def residual : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
    let B := block n (residual n n)
    residual n k - ∑ i, B.b i ^ k * B.a i

private def row (n : ℕ) := block n (residual n n)

private theorem finite_sum (k m : ℕ) :
    ∑ n ∈ range m, ∑ i, (row n).b i ^ k * (row n).a i =
      (if k = 0 then 1 else 0) - residual m k := by
  induction m with
  | zero => simp [residual]
  | succ n ih =>
    rw [sum_range_succ, ih, residual]
    unfold row
    ring

private theorem decay_sum (k : ℕ) :
    Summable fun i : Σ n, Fin (n + 1) => ‖(row i.1).a i.2‖ * (row i.1).b i.2 ^ k := by
  refine (summable_sigma_of_nonneg (f := fun i : Σ n, Fin (n + 1) =>
    ‖(row i.1).a i.2‖ * (row i.1).b i.2 ^ k) (fun i => mul_nonneg (norm_nonneg _)
    (pow_nonneg (zero_lt_one.trans ((row i.1).large i.2)).le k))).mpr ?_
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [tsum_fintype, Real.norm_of_nonneg (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _)
    (pow_nonneg (zero_lt_one.trans ((row n).large i)).le k))]
  exact (row n).small k hn

private theorem hasSum_moment (k : ℕ) :
    HasSum (fun i : Σ n, Fin (n + 1) => (row i.1).b i.2 ^ k * (row i.1).a i.2)
      (if k = 0 then 1 else 0) := by
  have hs : Summable fun i : Σ n, Fin (n + 1) => (row i.1).b i.2 ^ k * (row i.1).a i.2 := by
    refine Summable.of_norm_bounded (decay_sum k) fun i => ?_
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg
      (zero_lt_one.trans ((row i.1).large i.2)).le k), mul_comm]
  rw [hs.hasSum_iff, hs.tsum_sigma, tsum_eq_sum (s := range (k + 1))]
  · simp only [tsum_fintype]
    rw [finite_sum, residual]
    change _ - (residual k k - ∑ i, (row k).b i ^ k * (row k).a i) = _
    rw [(row k).moment k le_rfl, ite_eq_left rfl, sub_self, sub_zero]
  · intro n hn
    have h : k < n := Nat.le_of_not_gt (mt mem_range.mpr hn)
    rw [tsum_fintype, (row n).moment k h.le, ite_eq_right h.ne]

def weights : Extrapolation where
  I := Σ n, Fin (n + 1)
  b i := (row i.1).b i.2
  a i := (row i.1).a i.2
  large i := (row i.1).large i.2
  decay := decay_sum
  moment := hasSum_moment

end Extrapolation
end Langlands.Endoscopy.GeometricTransfer.ChamberExtension
