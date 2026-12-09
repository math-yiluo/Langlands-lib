import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive linear corrections

A uniform seminorm bound controls the early factors of a residual.
A bound with loss of one seminorm and geometric decay controls any
fixed number of its final factors.
-/

set_option autoImplicit false

namespace Langlands.Analysis

open Finset

variable {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The residual after applying the first `n` linear error maps in order. -/
def successiveCorrectionResidual (R : ℕ → E →ₗ[𝕜] E) : ℕ → E →ₗ[𝕜] E
  | 0 => LinearMap.id
  | n + 1 => (R n).comp (successiveCorrectionResidual R n)

/-- The partial sum of the corrections is the input minus its final residual. -/
theorem sum_successiveCorrections (R : ℕ → E →ₗ[𝕜] E) (x : E) (n : ℕ) :
    ∑ i ∈ range n, ((LinearMap.id : E →ₗ[𝕜] E) - R i) (successiveCorrectionResidual R i x) =
      x - successiveCorrectionResidual R n x := by
  induction n with
  | zero => simp [successiveCorrectionResidual]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [successiveCorrectionResidual, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    abel

/-- The loss of finitely many seminorms gives any prescribed geometric rate for
the residual, uniformly for the parameterized families of error maps. -/
theorem exists_successiveCorrectionResidual_le (p : ℕ → Seminorm 𝕜 E) (hp : Monotone p)
    (R : ι → ℕ → E →ₗ[𝕜] E) {B a : ℝ} (hB : 1 ≤ B) (ha : 0 ≤ a) (ha₁ : a < 1)
    (A : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m)
    (hbounded : ∀ i m n x, p m (R i n x) ≤ B * p m x)
    (hsmall : ∀ i m n x, p m (R i n x) ≤ A m * a ^ n * p (m + 1) x)
    (m : ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∃ k : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ i n x, p m (successiveCorrectionResidual (R i) n x) ≤ C * q ^ n * p k x := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hfixed (i : ι) (m n : ℕ) (x : E) :
      p m (successiveCorrectionResidual (R i) n x) ≤ B ^ n * p m x := by
    induction n with
    | zero => simp [successiveCorrectionResidual]
    | succ n ih =>
      change p m (R i n (successiveCorrectionResidual (R i) n x)) ≤ _
      calc
        _ ≤ B * p m (successiveCorrectionResidual (R i) n x) := hbounded i m n _
        _ ≤ B * (B ^ n * p m x) := mul_le_mul_of_nonneg_left ih hB₀.le
        _ = _ := by rw [pow_succ']; ring
  have htail (j m : ℕ) : ∃ L ≥ (0 : ℝ), ∀ i n x,
      p m (successiveCorrectionResidual (R i) (n + j) x) ≤
        L * (a ^ j) ^ n * p (m + j) (successiveCorrectionResidual (R i) n x) := by
    induction j generalizing m with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      simp
    | succ j ih =>
      obtain ⟨L, hL, hLtail⟩ := ih (m + 1)
      refine ⟨A m * L, mul_nonneg (hA m) hL, ?_⟩
      intro i n x
      have hmn : m + 1 + j = m + (j + 1) := by omega
      change p m (R i (n + j) (successiveCorrectionResidual (R i) (n + j) x)) ≤ _
      calc
        _ ≤ A m * a ^ (n + j) *
            p (m + 1) (successiveCorrectionResidual (R i) (n + j) x) := hsmall i m _ _
        _ ≤ A m * a ^ n * (L * (a ^ j) ^ n *
            p (m + 1 + j) (successiveCorrectionResidual (R i) n x)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha₁.le (Nat.le_add_right n j))
              (hA m)) (hLtail i n x) (apply_nonneg _ _) (mul_nonneg (hA m) (pow_nonneg ha _))
        _ = _ := by rw [hmn, pow_succ', mul_pow]; ring
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hq hB₀) ha₁
  have hjq : a ^ j * B ≤ q := (lt_div_iff₀ hB₀).1 hj |>.le
  obtain ⟨L, hL, hLtail⟩ := htail j m
  have hstep (i : ι) (n : ℕ) (x : E) :
      p m (successiveCorrectionResidual (R i) (n + j) x) ≤ L * q ^ n * p (m + j) x := by
    calc
      _ ≤ L * (a ^ j) ^ n * p (m + j) (successiveCorrectionResidual (R i) n x) :=
        hLtail i n x
      _ ≤ L * (a ^ j) ^ n * (B ^ n * p (m + j) x) :=
        mul_le_mul_of_nonneg_left (hfixed i (m + j) n x) (by positivity)
      _ = L * (a ^ j * B) ^ n * p (m + j) x := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjq n) hL) (apply_nonneg _ _)
  refine ⟨m + j, (L + B ^ j) / q ^ j, by positivity, ?_⟩
  intro i n x
  have hnq : q ^ (n - j) ≤ q ^ n / q ^ j := by
    apply (le_div_iff₀ (pow_pos hq j)).2
    rw [← pow_add]
    exact pow_le_pow_of_le_one hq.le hq₁ (by omega)
  calc
    _ ≤ (L + B ^ j) * q ^ (n - j) * p (m + j) x := by
      by_cases hjn : j ≤ n
      · have hk := hstep i (n - j) x
        rw [Nat.sub_add_cancel hjn] at hk
        exact hk.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pow_nonneg hB₀.le j))
            (pow_nonneg hq.le _)) (apply_nonneg _ _))
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hjn), pow_zero, mul_one]
        apply (hfixed i m n x).trans
        exact mul_le_mul ((pow_le_pow_right₀ hB (Nat.le_of_not_ge hjn)).trans
          (le_add_of_nonneg_left hL)) (hp (Nat.le_add_right m j) x) (apply_nonneg _ _)
          (by positivity)
    _ ≤ (L + B ^ j) * (q ^ n / q ^ j) * p (m + j) x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnq (by positivity))
        (apply_nonneg _ _)
    _ = _ := by ring

end Langlands.Analysis
