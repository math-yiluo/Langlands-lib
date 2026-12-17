import Langlands.Global.GeneralLinearResidualBlockSwapQuotientContour

/-! # Clearing a single possible pole on the right half-plane -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology Classical
open Langlands.Analysis Langlands.Global.CuspidalPairEisenstein
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual

/-- Continue the initial values after multiplying by the equation of the
possible pole only when the pair condition holds. -/
def HasPairClearing (f : ℂ → ℂ) (cond : Prop) : Prop :=
  ∃ R : ℂ → ℂ, (∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ R z) ∧
    (∀ T : ℝ, HasPolynomialGrowthOnVerticalStrip 0 T R) ∧
    ∃ a : ℝ, ∀ z : ℂ, a < z.re → R z = (if cond then z - 1 else 1) * f z

variable {f M : ℂ → ℂ} {cond : Prop} {σ : ℝ}

private theorem strip_of_div_sub_one {R N : ℂ → ℂ}
    (ha : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ R z)
    (he : ∀ z : ℂ, 0 ≤ z.re → z ≠ 1 → N z / (z - 1) = R z)
    {T : ℝ} (hg : HasPolynomialGrowthOnVerticalStrip 0 T N) :
    HasPolynomialGrowthOnVerticalStrip 0 T R := by
  have hk := (isCompact_closedBall (1 : ℂ) 1).inter_right
    (isClosed_le (continuous_const (y := (0 : ℝ))) continuous_re)
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn (f := R)
    (fun z hz => (ha z hz.2).continuousAt.continuousWithinAt)
  obtain ⟨C, p, hC, hb⟩ := hg
  refine ⟨max C D, p, le_max_of_le_left hC, fun z hz => ?_⟩
  by_cases hd : ‖z - 1‖ ≤ 1
  · have h₁ : z ∈ closedBall (1 : ℂ) 1 := by rwa [mem_closedBall, dist_eq_norm]
    exact (hD z ⟨h₁, hz.1⟩).trans ((le_max_right C D).trans
      (le_mul_of_one_le_right (le_max_of_le_left hC)
        (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))))
  · have hn : z ≠ 1 := by rintro rfl; simp at hd
    rw [← he z hz.1 hn, norm_div]
    exact (div_le_self (norm_nonneg _) (le_of_not_ge hd)).trans
      ((hb z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

/-- The pole profile and the quotient estimate give precisely the clearing
specified by the pair condition. Continuity on an initial half-plane identifies
point values there with the meromorphic normal form. -/
theorem HasPairClearing.of_quotient (h : IsBoundedContourContinuation f M cond σ)
    (hg : HasRightQuotientContinuation f) {a : ℝ}
    (hc : ∀ z : ℂ, a < z.re → ContinuousAt f z) : HasPairClearing f cond := by
  have hM := h.2.1
  have hp := h.2.2.1
  have grow (T : ℝ) : HasPolynomialGrowthOnVerticalStrip 0 T (rightHalfPlanePoleNumerator M) := by
    obtain ⟨C, p, hC, hb⟩ := h.numerator_growth_of_quotient (a := max T (σ + 1))
      (lt_max_of_lt_right (by linarith)) hg
    exact ⟨C, p, hC, fun z hz => hb z ⟨hz.1, hz.2.trans (le_max_left _ _)⟩⟩
  have right (z : ℂ) (hz : max σ a < z.re) :
      toMeromorphicNFOn M univ z = f z ∧ rightHalfPlanePoleNumerator M z = (z - 1) * f z := by
    obtain ⟨hs, ha⟩ := max_lt_iff.mp hz
    have h1 := h.1.trans_lt hs
    have h0 := zero_le_one.trans h1.le
    have hn : z ≠ 1 := by rintro rfl; simp at h1
    have het : toMeromorphicNFOn M univ =ᶠ[𝓝[≠] z] f := by
      apply (hM.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)).trans
      filter_upwards [(continuous_re.continuousAt.continuousWithinAt
        (s := ({z} : Set ℂ)ᶜ)).eventually (lt_mem_nhds hs)] with u hu
      exact h.2.2.2.1 u hu
    have ht : Tendsto (toMeromorphicNFOn M univ) (𝓝[≠] z) (𝓝 (toMeromorphicNFOn M univ z)) :=
      (analyticAt_toMeromorphicNFOn_of_meromorphicOrderAt_nonneg hM
        (hp.1 z h0 hn)).continuousAt.continuousWithinAt
    have eq := tendsto_nhds_unique (ht.congr' het)
      (show Tendsto f (𝓝[≠] z) (𝓝 (f z)) from (hc z ha).continuousWithinAt)
    refine ⟨eq, ?_⟩
    rw [mul_comm, ← eq, ← div_eq_iff (sub_ne_zero.mpr hn)]
    exact hp.numerator_div_sub_one hM h0 hn
  by_cases hcond : cond
  · refine ⟨rightHalfPlanePoleNumerator M, fun _ hz => hp.analyticAt_numerator hM hz,
      grow, max σ a, fun z hz => ?_⟩
    simpa only [ite_eq_left hcond] using (right z hz).2
  · have ha (z : ℂ) (hz : 0 ≤ z.re) : AnalyticAt ℂ (toMeromorphicNFOn M univ) z := by
      apply analyticAt_toMeromorphicNFOn_of_meromorphicOrderAt_nonneg hM
      by_cases hn : z = 1
      · subst z
        exact le_of_not_gt fun hneg => hcond (hp.2.2 hneg)
      exact hp.1 z hz hn
    refine ⟨_, ha, fun T => strip_of_div_sub_one ha
      (fun _ hz hn => hp.numerator_div_sub_one hM hz hn) (grow T), max σ a, fun z hz => ?_⟩
    simpa only [ite_eq_right hcond, one_mul] using (right z hz).1

end Langlands.Global.GeneralLinearResidual
