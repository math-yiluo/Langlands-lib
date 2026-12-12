import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Exponential

/-! # Exponential decay at a real endpoint of a holomorphic family -/

noncomputable section

set_option autoImplicit false

open Metric Set

namespace Langlands.Analysis.SeveralComplex

/-- Exponential decay on every compact subinterval to the right of zero
extends to zero at a smaller exponential rate when the holomorphic family
has uniform exponential growth on a complex disk about zero. -/
def ExponentialDecayAtIntervalEndpointStatement : Prop :=
  ∀ {ι : Type*} (F : ℂ → ι → ℂ) (s : ι → ℝ) (r C M c : ℝ),
    (∀ i, 0 ≤ s i) → 0 < r → 0 ≤ C → 0 ≤ M → 0 < c →
    (∀ i, DifferentiableOn ℂ (fun z => F z i) (ball 0 r)) →
    (∀ z ∈ ball (0 : ℂ) r, ∀ i, ‖F z i‖ ≤ C * Real.exp (M * s i)) →
    (∀ a b : ℝ, 0 < a → a ≤ b → b < r → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc a b, ∀ i, ‖F (x : ℂ) i‖ ≤ A * Real.exp (-c * s i)) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖F 0 i‖ ≤ B * Real.exp (-(c / 2) * s i)

set_option maxHeartbeats 600000 in
theorem exponentialDecayAtIntervalEndpoint : ExponentialDecayAtIntervalEndpointStatement := by
  intro ι F s r C M c hs hr hC hM hc hF hDisk hInterval
  let d := min (1 / 2) (c / (4 * (M + c)))
  have hd : 0 < d := lt_min (by norm_num) (div_pos hc (by positivity))
  have hd₁ : d ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hdM : 2 * (M + c) * d ≤ c / 2 := by
    have hd' : d ≤ c / (4 * (M + c)) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 4 * (M + c) by positivity)).mp hd'
    nlinarith only [h, show d * (4 * (M + c)) = 2 * (2 * (M + c) * d) by ring]
  let b := r / 8
  have hb : 0 < b := div_pos hr (by norm_num)
  let U : Set ℂ := {z | (0 ≤ z.re ∧ z.re ≤ 1) ∧ (-1 ≤ z.im ∧ z.im ≤ 1)}
  have hUclosed : IsClosed U :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
  have hUd (z : ℂ) (hz : z ∈ U) : ‖z‖ ≤ 2 := by
    have hRe : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
    have hIm : |z.im| ≤ 1 := abs_le.mpr hz.2
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have hUbounded : Bornology.IsBounded U := isBounded_closedBall.subset
    fun z hz => mem_closedBall_zero_iff.mpr (hUd z hz)
  have hdU : (d : ℂ) ∈ U := by
    change (0 ≤ (d : ℂ).re ∧ (d : ℂ).re ≤ 1) ∧ (-1 ≤ (d : ℂ).im ∧ (d : ℂ).im ≤ 1)
    simpa only [Complex.ofReal_re, Complex.ofReal_im] using And.intro ⟨hd.le, hd₁⟩
      (show (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 by norm_num)
  let q (z : ℂ) : ℂ := (b : ℂ) * ((d : ℂ) ^ 2 - z ^ 2)
  have hq : Differentiable ℂ q :=
    ((differentiable_const _).sub (differentiable_id.pow 2)).const_mul _
  have hqU (z : ℂ) (hz : z ∈ U) : q z ∈ ball 0 r := by
    rw [mem_ball_zero_iff]
    calc
      ‖q z‖ ≤ b * (d ^ 2 + ‖z‖ ^ 2) := by
        simp only [q, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
        apply mul_le_mul_of_nonneg_left _ hb.le
        exact (norm_sub_le _ _).trans_eq (by
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hd.le])
      _ ≤ b * (1 ^ 2 + 2 ^ 2) := by gcongr; exact hUd z hz
      _ < r := by dsimp [b]; linarith
  have hright : b * (d ^ 2 + 1) < r := by
    have hd₂ : d ^ 2 ≤ 1 := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    dsimp [b]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hd₂)]
  obtain ⟨A, hA, hAbound⟩ :=
    hInterval (b * d ^ 2) (b * (d ^ 2 + 1)) (by positivity) (by gcongr; linarith) hright
  have hqleft (z : ℂ) (hz₀ : z.re = 0) :
      q z = ((b * (d ^ 2 + z.im ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [q, pow_two, Complex.mul_re, hz₀]
    · simp [q, pow_two, Complex.mul_im, hz₀]
  let p (z : ℂ) : ℂ := z * (2 - z)
  have hp : Differentiable ℂ p := differentiable_id.mul ((differentiable_const _).sub differentiable_id)
  have hpRe (z : ℂ) : (p z).re = 2 * z.re - z.re ^ 2 + z.im ^ 2 := by
    simp only [p, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hp₀ (z : ℂ) (hz : z ∈ U) : 0 ≤ (p z).re := by
    rw [hpRe]
    have h := mul_nonneg hz.1.1 (show 0 ≤ 2 - z.re by linarith [hz.1.2])
    nlinarith [sq_nonneg z.im]
  have hpBad (z : ℂ) (hz : z ∈ frontier U) (hl : z.re ≠ 0) : 1 ≤ (p z).re := by
    have hzU := hUclosed.closure_eq ▸ frontier_subset_closure hz
    obtain ⟨⟨hl', hr'⟩, hb', ht'⟩ := hzU
    rw [hpRe]
    have hh := mul_nonneg hl' (show 0 ≤ 2 - z.re by linarith)
    rcases eq_or_lt_of_le hr' with htop | htop
    · rw [htop]
      nlinarith [sq_nonneg z.im]
    rcases eq_or_lt_of_le hb' with hbot | hbot
    · rw [← hbot]
      nlinarith
    rcases eq_or_lt_of_le ht' with hhigh | hhigh
    · rw [hhigh]
      nlinarith
    let V : Set ℂ := {z | (0 < z.re ∧ z.re < 1) ∧ (-1 < z.im ∧ z.im < 1)}
    have hVopen : IsOpen V :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hVU : V ⊆ U := fun _ h => ⟨⟨h.1.1.le, h.1.2.le⟩, h.2.1.le, h.2.2.le⟩
    exact (hz.2 (interior_maximal hVU hVopen ⟨⟨lt_of_le_of_ne hl' hl.symm, htop⟩, hbot, hhigh⟩)).elim
  refine ⟨max C A, hC.trans (le_max_left _ _), fun i => ?_⟩
  let H (z : ℂ) : ℂ := F (q z) i * Complex.exp
    (((s i : ℝ) : ℂ) * ((c : ℂ) - ((M + c : ℝ) : ℂ) * p z))
  have hH : DifferentiableOn ℂ H U :=
    ((hF i).comp hq.differentiableOn hqU).mul
      (Complex.differentiable_exp.comp
        (((differentiable_const _).sub (hp.const_mul _)).const_mul _)).differentiableOn
  have hNorm (z : ℂ) : ‖H z‖ =
      ‖F (q z) i‖ * Real.exp (s i * (c - (M + c) * (p z).re)) := by
    simp [H, Complex.norm_exp, Complex.mul_re, Complex.sub_re]
  have hBoundary (z : ℂ) (hz : z ∈ frontier U) : ‖H z‖ ≤ max C A := by
    have hzU : z ∈ U := hUclosed.closure_eq ▸ frontier_subset_closure hz
    rw [hNorm]
    by_cases hz₀ : z.re = 0
    · have hq' := hqleft z hz₀
      have hval : b * (d ^ 2 + z.im ^ 2) ∈ Icc (b * d ^ 2) (b * (d ^ 2 + 1)) := by
        obtain ⟨_, him⟩ := hzU
        have hsq : z.im ^ 2 ≤ 1 := by
          have h := mul_nonneg (show 0 ≤ 1 - z.im by linarith [him.2])
            (show 0 ≤ 1 + z.im by linarith [him.1])
          nlinarith
        exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hb.le,
          mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hb.le⟩
      have hExp : s i * (c - (M + c) * (p z).re) ≤ c * s i := by
        nlinarith [mul_nonneg (hs i) (mul_nonneg (add_nonneg hM hc.le) (hp₀ z hzU))]
      calc
        _ ≤ (A * Real.exp (-c * s i)) * Real.exp (c * s i) := by
          rw [hq']
          gcongr
          exact hAbound _ hval i
        _ = A := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ max C A := le_max_right _ _
    · have hExp : s i * (c - (M + c) * (p z).re) ≤ -(M * s i) := by
        nlinarith [mul_nonneg (hs i) (mul_nonneg (add_nonneg hM hc.le)
          (sub_nonneg.mpr (hpBad z hz hz₀)))]
      calc
        _ ≤ (C * Real.exp (M * s i)) * Real.exp (-(M * s i)) := by
          gcongr
          exact hDisk _ (hqU z hzU) i
        _ = C := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ max C A := le_max_left _ _
  have hHcl : DifferentiableOn ℂ H (closure U) := hUclosed.closure_eq.symm ▸ hH
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hUbounded hHcl.diffContOnCl
    hBoundary (subset_closure hdU)
  rw [hNorm, hpRe, show q (d : ℂ) = 0 by simp [q]] at h
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have hExp : (c / 2) * s i ≤ s i * (c - (M + c) * (2 * d - d ^ 2)) := by
    nlinarith [mul_nonneg (hs i) (sub_nonneg.mpr hdM),
      mul_nonneg (hs i) (mul_nonneg (add_nonneg hM hc.le) (sq_nonneg d))]
  calc
    ‖F 0 i‖ = (‖F 0 i‖ * Real.exp ((c / 2) * s i)) * Real.exp (-(c / 2) * s i) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ ≤ max C A * Real.exp (-(c / 2) * s i) := by
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hExp) (norm_nonneg _)).trans h) (Real.exp_pos _).le

end Langlands.Analysis.SeveralComplex
