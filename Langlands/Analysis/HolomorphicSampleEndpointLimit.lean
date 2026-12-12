import Langlands.Analysis.SeveralComplex.ExponentialDecayAtIntervalEndpoint
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform convergence of holomorphic sample families at a real endpoint -/

noncomputable section

set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace Langlands.Analysis

/-- If consecutive holomorphic samples approach each other exponentially
on compact subintervals, with a uniform exponential growth bound on the disk,
then their pointwise limits at the endpoint are approached uniformly. -/
def HolomorphicSampleEndpointLimitStatement : Prop :=
  ∀ {A : Type*} (F : ℝ → A → ℂ → ℂ) (L : A → ℂ) (r C M c : ℝ),
    0 < r → 0 ≤ C → 0 ≤ M → 0 < c →
    (∀ t ≥ 0, ∀ a, DifferentiableOn ℂ (F t a) (ball 0 r)) →
    (∀ t ≥ 0, ∀ a z, z ∈ ball (0 : ℂ) r → ‖F t a z‖ ≤ C * Real.exp (M * t)) →
    (∀ l u : ℝ, 0 < l → l ≤ u → u < r →
      ∃ (B T : ℝ), 0 ≤ B ∧ 0 ≤ T ∧ ∀ t ≥ T, ∀ a x, x ∈ Icc l u →
        ‖F (t + 1) a (x : ℂ) - F t a (x : ℂ)‖ ≤ B * Real.exp (-c * t)) →
    (∀ a, Tendsto (fun t => F t a 0) atTop (𝓝 (L a))) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ a, ‖F t a 0 - L a‖ ≤ B * Real.exp (-(c / 2) * t)

set_option maxHeartbeats 650000 in
theorem holomorphicSampleEndpointLimit : HolomorphicSampleEndpointLimitStatement := by
  intro A F L r C M c hr hC hM hc hF hG hI hL
  let I := {t : ℝ // 0 ≤ t} × A
  let s (i : I) := i.1.val
  let Δ (z : ℂ) (i : I) := F (s i + 1) i.2 z - F (s i) i.2 z
  let C₀ := C * (Real.exp M + 1)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hs (i : I) : 0 ≤ s i := i.1.property
  have hΔ (i : I) : DifferentiableOn ℂ (fun z => Δ z i) (ball 0 r) :=
    (hF (s i + 1) (by linarith [hs i]) i.2).sub (hF (s i) (hs i) i.2)
  have hΔG (z : ℂ) (hz : z ∈ ball 0 r) (i : I) : ‖Δ z i‖ ≤ C₀ * Real.exp (M * s i) := by
    calc
      _ ≤ ‖F (s i + 1) i.2 z‖ + ‖F (s i) i.2 z‖ := norm_sub_le _ _
      _ ≤ C * Real.exp (M * (s i + 1)) + C * Real.exp (M * s i) :=
        add_le_add (hG _ (by linarith [hs i]) _ _ hz) (hG _ (hs i) _ _ hz)
      _ = _ := by rw [mul_add, mul_one, Real.exp_add]; dsimp [C₀]; ring
  have hΔI (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u) (hu : u < r) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc l u, ∀ i, ‖Δ (x : ℂ) i‖ ≤ B * Real.exp (-c * s i) := by
    obtain ⟨B, T, hB, hT, hsmall⟩ := hI l u hl hlu hu
    let C₁ := C₀ * Real.exp ((M + c) * T)
    refine ⟨max B C₁, hB.trans (le_max_left _ _), fun x hx i => ?_⟩
    rcases le_or_gt T (s i) with h | h
    · exact (hsmall (s i) h i.2 x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hxb : (x : ℂ) ∈ ball 0 r := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hl.le.trans hx.1)]
        exact hx.2.trans_lt hu
      have hExp : M * s i ≤ (M + c) * T + -c * s i := by
        nlinarith [mul_le_mul_of_nonneg_left h.le (add_nonneg hM hc.le)]
      calc
        _ ≤ C₀ * Real.exp (M * s i) := hΔG _ hxb i
        _ ≤ C₀ * Real.exp ((M + c) * T + -c * s i) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hC₀
        _ = C₁ * Real.exp (-c * s i) := by rw [Real.exp_add]; simp [C₁, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  obtain ⟨B, hB, hΔ₀⟩ := SeveralComplex.exponentialDecayAtIntervalEndpoint
    Δ s r C₀ M c hs hr hC₀ hM hc hΔ hΔG hΔI
  let q := Real.exp (-(c / 2))
  have hq₀ : 0 < q := Real.exp_pos _
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let N := B / (1 - q)
  have hN : 0 ≤ N := div_nonneg hB (sub_nonneg.mpr hq.le)
  refine ⟨N, hN, fun t ht a => ?_⟩
  let E := Real.exp (-(c / 2) * t)
  have hstep (n : ℕ) :
      ‖F (t + (n : ℝ) + 1) a 0 - F (t + (n : ℝ)) a 0‖ ≤ B * E * q ^ n := by
    have h := hΔ₀ (⟨t + (n : ℝ), by positivity⟩, a)
    change ‖F (t + (n : ℝ) + 1) a 0 - F (t + (n : ℝ)) a 0‖ ≤
      B * Real.exp (-(c / 2) * (t + (n : ℝ))) at h
    simpa only [mul_add, Real.exp_add, mul_assoc, ← Real.exp_nat_mul, mul_comm (n : ℝ), E, q] using h
  have hbound (n : ℕ) : ‖F (t + (n : ℝ)) a 0 - F t a 0‖ ≤ N * E * (1 - q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      calc
        _ ≤ ‖F (t + (n : ℝ) + 1) a 0 - F (t + (n : ℝ)) a 0‖ +
            ‖F (t + (n : ℝ)) a 0 - F t a 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B * E * q ^ n + N * E * (1 - q ^ n) := add_le_add (hstep n) ih
        _ = _ := by
          have hB' : B = N * (1 - q) := ((div_mul_cancel₀ B (sub_ne_zero.mpr hq.ne')).symm)
          rw [hB', pow_succ]
          ring
  have hbound' (n : ℕ) : ‖F (t + (n : ℝ)) a 0 - F t a 0‖ ≤ N * E :=
    (hbound n).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  have htime : Tendsto (fun n : ℕ => t + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => ‖F (t + (n : ℝ)) a 0 - F t a 0‖) atTop
      (𝓝 ‖L a - F t a 0‖) :=
    ((hL a).comp htime).sub_const (F t a 0) |>.norm
  rw [norm_sub_rev]
  exact le_of_tendsto' hlim hbound'

end Langlands.Analysis
