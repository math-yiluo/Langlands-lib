import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Selecting approximate minimizers from failure of a polynomial lower bound -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open Filter Topology

/-- A sequence of points and nonnegative weights on two functions. The first
weighted term is one, the second tends to zero, and their sum is asymptotically
minimal over the entire domain. -/
structure RayleighMinimizers {X : Type*} (E Q : X → ℝ) where
  x : ℕ → X
  a : ℕ → ℝ
  t : ℕ → ℝ
  a_pos : ∀ n, 0 < a n
  t_pos : ∀ n, 0 < t n
  scale : Tendsto a atTop (𝓝 0)
  unit : ∀ n, a n * E (x n) = 1
  small : Tendsto (fun n => t n * Q (x n)) atTop (𝓝 0)
  lower : ∀ n y, 1 ≤ t n * Q (x n) + a n * E y + t n * Q y

variable {X : Type*} {E Q : X → ℝ}

private theorem exists_rayleigh_weights (hE : ∀ x, 1 ≤ E x)
    (hQ : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x, E x ≤ B → c ≤ Q x)
    (hbad : ¬∃ (m : ℕ) (c : ℝ), 0 < c ∧ ∀ x, c ≤ E x ^ m * Q x)
    (B ε : ℝ) (hp : 0 < ε) :
    ∃ (x : X) (t : ℝ), B < E x ∧ 0 < t ∧ t * Q x = ε ∧
      ∀ y, 1 ≤ ε + (E x)⁻¹ * E y + t * Q y := by
  have hpos (x : X) : 0 < Q x := by
    obtain ⟨c, hc, h⟩ := hQ (E x)
    exact hc.trans_le (h x le_rfl)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hp (show 1 - ε < 1 by linarith)
  obtain ⟨c, hc, h⟩ := hQ B
  let S := E '' {x | E x ^ m * Q x < c}
  have hs : S.Nonempty := by
    by_contra hn
    exact hbad ⟨m, c, hc, fun x => le_of_not_gt fun hx => hn ⟨_, x, hx, rfl⟩⟩
  have hb : BddBelow S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hE x
  obtain ⟨_, ⟨x, hx, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf S) hp)
  change E x ^ m * Q x < c at hx
  have hxe := zero_lt_one.trans_le (hE x)
  have hxq := hpos x
  refine ⟨x, ε / Q x, ?_, div_pos hp hxq, div_mul_cancel₀ _ hxq.ne', fun y => ?_⟩
  · by_contra! hxb
    exact hx.not_ge ((h x hxb).trans (le_mul_of_one_le_left hxq.le (one_le_pow₀ (hE x))))
  have hye := zero_lt_one.trans_le (hE y)
  have hyq := hpos y
  by_cases hy : (1 - ε) * E x ≤ E y
  · have h₁ : 1 - ε ≤ (E x)⁻¹ * E y := by
      rw [← div_eq_inv_mul, le_div_iff₀ hxe]
      exact hy
    linarith [mul_pos (div_pos hp hxq) hyq]
  have hyc : c ≤ E y ^ m * Q y := by
    by_contra! hlt
    have hl := csInf_le hb (show E y ∈ S from ⟨y, hlt, rfl⟩)
    nlinarith [hE x]
  have hxy : Q x ≤ ε * Q y := by
    apply le_of_mul_le_mul_left _ (pow_pos hxe m)
    calc
      _ ≤ E y ^ m * Q y := hx.le.trans hyc
      _ ≤ ((1 - ε) * E x) ^ m * Q y := by gcongr; exact (lt_of_not_ge hy).le
      _ ≤ E x ^ m * (ε * Q y) := by
        rw [mul_pow, mul_comm ((1 - ε) ^ m), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm.le hyq.le) (by positivity)
  have h₁ : 1 ≤ ε / Q x * Q y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hxq, one_mul]
    exact hxy
  exact h₁.trans (le_add_of_nonneg_left (by positivity))

/-- If the test has a positive uniform lower bound on each bounded energy
set but admits no polynomial lower bound, then approximate minimizers exist. -/
theorem nonempty_rayleighMinimizers (hE : ∀ x, 1 ≤ E x)
    (hQ : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x, E x ≤ B → c ≤ Q x)
    (hbad : ¬∃ (m : ℕ) (c : ℝ), 0 < c ∧ ∀ x, c ≤ E x ^ m * Q x) :
    Nonempty (RayleighMinimizers E Q) := by
  choose x t hx ht hu hl using fun n : ℕ =>
    exists_rayleigh_weights hE hQ hbad n (1 / (n + 1 : ℝ)) (by positivity)
  have he : Tendsto (fun n => E (x n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hx n).le) tendsto_natCast_atTop_atTop
  have hp (n : ℕ) := zero_lt_one.trans_le (hE (x n))
  refine ⟨⟨x, fun n => (E (x n))⁻¹, t, fun n => inv_pos.mpr (hp n), ht,
    tendsto_inv_atTop_zero.comp he, fun n => inv_mul_cancel₀ (hp n).ne', ?_, ?_⟩⟩
  · simp_rw [hu]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n y
    rw [hu]
    exact hl n y

end Langlands.Analysis
