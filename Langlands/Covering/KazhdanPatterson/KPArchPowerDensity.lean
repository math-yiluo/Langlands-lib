import Langlands.Covering.KazhdanPatterson.KPArchCartan

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real
namespace Langlands.KazhdanPatterson.KPArchRadial

/-- Excess of the normalized positive diagonal at logarithmic ratio `t`. -/
def gap (t : ℝ) : ℝ := 2 * cosh t - 2

@[simp] theorem gap_zero : gap 0 = 0 := by simp [gap]
@[simp] theorem gap_neg (t : ℝ) : gap (-t) = gap t := by simp [gap]
theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := by unfold gap; linarith [one_le_cosh t]

theorem gap_strictMono : StrictMonoOn gap (Ici 0) := by
  intro x hx y hy hxy
  unfold gap
  linarith [cosh_strictMonoOn hx hy hxy]

def gapInv (r : ℝ) : ℝ := arcosh (1 + r / 2)

theorem gapInv_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gapInv r := arcosh_nonneg (by linarith)

theorem gap_gapInv {r : ℝ} (hr : 0 ≤ r) : gap (gapInv r) = r := by
  rw [gap, gapInv, cosh_arcosh (by linarith : 1 ≤ 1 + r / 2)]
  ring

theorem gapInv_gap {t : ℝ} (ht : 0 ≤ t) : gapInv (gap t) = t := by
  rw [gapInv, gap, show 1 + (2 * cosh t - 2) / 2 = cosh t by ring, arcosh_cosh ht]

theorem continuousOn_gapInv : ContinuousOn gapInv (Ici 0) := by
  apply continuousOn_arcosh.comp (f := fun r : ℝ => 1 + r / 2) (by fun_prop)
  intro x hx
  simp only [mem_Ici] at *
  linarith

/-- Continuous Jacobian for the substitution from `gap t` to `gap (n*t)`. -/
def powerJac (n : ℕ) (t : ℝ) : ℝ :=
  n * ∑ i ∈ Finset.range n, (exp t) ^ i * (exp (-t)) ^ (n - 1 - i)

theorem continuous_powerJac (n : ℕ) : Continuous (powerJac n) := by unfold powerJac; fun_prop

@[simp] theorem powerJac_zero (n : ℕ) : powerJac n 0 = (n : ℝ) ^ 2 := by simp [powerJac, sq]

theorem powerJac_pos {n : ℕ} (hn : 0 < n) (t : ℝ) : 0 < powerJac n t := by
  apply mul_pos (Nat.cast_pos.mpr hn)
  exact Finset.sum_pos (fun i _ => by positivity) (Finset.nonempty_range_iff.mpr hn.ne')

theorem powerJac_mul (n : ℕ) (t : ℝ) : powerJac n t * (2 * sinh t) = 2 * sinh (n * t) * n := by
  rw [powerJac, sinh_eq, sinh_eq]
  have h := geom_sum₂_mul (exp t) (exp (-t)) n
  rw [← exp_nat_mul, ← exp_nat_mul, mul_neg] at h
  linear_combination (n : ℝ) * h

/-- Transfer of the one-dimensional density for a complex place. -/
def powerDensity (n : ℕ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (powerJac n (gapInv r / n))⁻¹ • f (gap (gapInv r / n))

theorem continuousOn_powerDensity {n : ℕ} (hn : 0 < n) {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (powerDensity n f) (Ici 0) := by
  have h := continuousOn_gapInv.div_const (n : ℝ)
  refine ((continuous_powerJac n).comp_continuousOn h |>.inv₀ fun r _ => (powerJac_pos hn _).ne').smul ?_
  exact hf.comp ((show Continuous gap by unfold gap; fun_prop).comp_continuousOn h)
    (fun _ _ => gap_nonneg _)

theorem powerDensity_gap {n : ℕ} (hn : 0 < n) (f : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    powerDensity n f (gap (n * t)) = (powerJac n t)⁻¹ • f (gap t) := by
  rw [powerDensity, gapInv_gap (by positivity), mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

private theorem tail_gap (c : ℝ) (hc : 0 < c) (f : ℝ → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi (gap (c * a)), f x) =
      ∫ t in Ioi a, (2 * sinh (c * t) * c) • f (gap (c * t)) := by
  have hs : StrictMonoOn (fun t => gap (c * t)) (Ici a) := by
    intro x hx y hy hxy
    exact gap_strictMono (mul_nonneg hc.le (ha.trans hx)) (mul_nonneg hc.le (ha.trans hy))
      (mul_lt_mul_of_pos_left hxy hc)
  have him : (fun t => gap (c * t)) '' Ioi a = Ioi (gap (c * a)) := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hs self_mem_Ici (Ioi_subset_Ici_self ht) ht
    · intro hr
      have hr' : 0 ≤ r := (gap_nonneg _).trans (le_of_lt hr)
      have he : c * (gapInv r / c) = gapInv r := mul_div_cancel₀ _ hc.ne'
      refine ⟨gapInv r / c, ?_, by dsimp only; rw [he, gap_gapInv hr']⟩
      apply (lt_div_iff₀ hc).mpr
      rw [mul_comm]
      apply (gap_strictMono.lt_iff_lt (mul_nonneg hc.le ha) (gapInv_nonneg hr')).mp
      rw [gap_gapInv hr']
      exact hr
  rw [← him]
  refine integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi ?_
    (hs.monotoneOn.mono Ioi_subset_Ici_self) f
  intro t _
  have h := (((hasDerivAt_cosh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)).const_mul 2).sub_const 2
  simpa [gap, Function.comp_def, mul_assoc] using h.hasDerivWithinAt (s := Ioi a)

theorem powerDensity_tail {n : ℕ} (hn : 0 < n) (f : ℝ → ℂ) (a : ℝ) :
    (∫ x in Ioi (gap (n * a)), powerDensity n f x) = ∫ x in Ioi (gap a), f x := by
  suffices H : ∀ b : ℝ, 0 ≤ b → (∫ x in Ioi (gap (n * b)), powerDensity n f x) =
      ∫ x in Ioi (gap b), f x by
    rcases le_total 0 a with h | h
    · exact H a h
    · simpa only [mul_neg, gap_neg] using H (-a) (neg_nonneg.mpr h)
  intro b hb
  rw [tail_gap n (by positivity) _ hb, show gap b = gap (1 * b) by rw [one_mul], tail_gap 1 one_pos f hb]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [one_mul, mul_one, powerDensity_gap hn f (hb.trans (le_of_lt ht)), ← powerJac_mul,
    mul_comm (powerJac n t), mul_smul, smul_inv_smul₀ (powerJac_pos hn _).ne']

section Plane

variable {E : Type*} [Nontrivial E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]

theorem integral_shift_norm_sq (hd : Module.finrank ℝ E = 2) (f : ℝ → ℂ) (a : ℝ) :
    (∫ z, f (a + ‖z‖ ^ 2) ∂ν) = ν.real (Metric.ball 0 1) • ∫ r in Ioi a, f r := by
  have he : (fun x : ℝ => a + x ^ 2) '' Ioi 0 = Ioi a := by
    ext r
    constructor
    · rintro ⟨x, (hx : 0 < x), rfl⟩
      exact lt_add_of_pos_right a (sq_pos_of_pos hx)
    · intro hr
      exact ⟨√(r-a), Real.sqrt_pos.mpr (sub_pos.mpr hr), by
        dsimp only
        rw [Real.sq_sqrt (sub_nonneg.mpr (le_of_lt hr)), add_sub_cancel]⟩
  have h : (∫ r in Ioi a, f r) = ∫ x in Ioi (0 : ℝ), (2*x) • f (a + x ^ 2) := by
    rw [← he]
    refine integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi ?_ ?_ f
    · intro x _
      simpa using ((hasDerivAt_pow 2 x).const_add a).hasDerivWithinAt (s := Ioi 0)
    · intro x (hx : 0 < x) y _ hxy
      dsimp only
      gcongr
  rw [integral_fun_norm_addHaar ν (fun x => f (a + x ^ 2)), hd, h]
  simp only [Nat.reduceSub, pow_one, mul_smul]
  rw [integral_smul (2 : ℝ)]
  simp only [two_smul, smul_add]

theorem integral_powerDensity (hd : Module.finrank ℝ E = 2) {n : ℕ} (hn : 0 < n)
    (f : ℝ → ℂ) (a : ℝ) :
    (∫ z, powerDensity n f (gap (n * a) + ‖z‖ ^ 2) ∂ν) = ∫ z, f (gap a + ‖z‖ ^ 2) ∂ν := by
  rw [integral_shift_norm_sq ν hd, integral_shift_norm_sq ν hd, powerDensity_tail hn]

end Plane
end Langlands.KazhdanPatterson.KPArchRadial
