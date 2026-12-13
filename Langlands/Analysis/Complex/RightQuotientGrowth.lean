import Langlands.Analysis.Complex.RightQuotientStrip

/-! # Linear growth for a quotient with one possible simple pole -/

noncomputable section

open Complex Filter Set
open scoped Topology
set_option autoImplicit false

namespace Langlands.ComplexAnalysis

open Langlands.LocalFactor.Archimedean (HasStripExponentialGrowth)

/-- A common entire denominator of exponential growth on all strips
such that the resulting numerator has exponential growth on right strips.
The product identity allows a discrete exceptional set. -/
def HasRightQuotientGrowth (M : ℂ → ℂ) : Prop :=
  ∃ G F : ℂ → ℂ, Differentiable ℂ G ∧ (∃ z, G z ≠ 0) ∧ HasStripExponentialGrowth G ∧
    HasRightStripExponentialGrowth F ∧ G * M =ᶠ[codiscrete ℂ] F

variable {M N : ℂ → ℂ}

namespace QuotientContour

private def line (a y : ℝ) := (a : ℂ) + (y : ℂ) * I

private theorem line_re (a y : ℝ) : (line a y).re = a := by simp [line]

private theorem line_tendsto (a y : ℝ) : Tendsto (line a) (𝓝[≠] y) (𝓝[≠] line a y) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous (line a) by unfold line; fun_prop).continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change line a x ≠ line a y
  intro h
  exact hx (by simpa [line] using congrArg Complex.im h : x = y)

private def q (N : ℂ → ℂ) (C : ℝ) (z : ℂ) :=
  N z / (z + 1) / (C : ℂ)

private theorem pos_norm_add_one {z : ℂ} (hz : 0 ≤ z.re) : 0 < ‖z + 1‖ := by
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  simp only [add_re, one_re]
  linarith

private theorem norm_sub_one_le {z : ℂ} (hz : 0 ≤ z.re) : ‖z - 1‖ ≤ ‖z + 1‖ := by
  have h : ‖z - 1‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, add_re, one_re, sub_im, add_im, one_im]
    linarith
  nlinarith [norm_nonneg (z + 1)]

private theorem analytic_q (hp : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ N z)
    (C : ℝ) (z : ℂ) (hz : 0 ≤ z.re) : AnalyticAt ℂ (q N C) z :=
  ((hp z hz).div (analyticAt_id.add analyticAt_const)
    (norm_pos_iff.mp (pos_norm_add_one hz))).div_const

private theorem transfer (hp : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ N z)
    (hM : ∀ z : ℂ, 0 ≤ z.re → N =ᶠ[𝓝[≠] z] fun u => (u - 1) * M u)
    {C : ℝ} (hC : 0 < C) {G : ℂ → ℂ} {D : ℂ → ℝ} {z : ℂ} (hz : 0 ≤ z.re)
    (hG : ContinuousAt G z) (hD : ContinuousAt D z)
    (h : ∀ᶠ u in 𝓝[≠] z, u.re = z.re → ‖G u * M u‖ ≤ D u * C) :
    ‖G z * q N C z‖ ≤ D z := by
  have ht : Tendsto (line z.re) (𝓝[≠] z.im) (𝓝[≠] z) := by
    have ht := line_tendsto z.re z.im
    rwa [show line z.re z.im = z from Complex.re_add_im z] at ht
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have he := hM z hz
  refine le_of_tendsto_of_tendsto
    ((hG.mul (analytic_q hp C z hz).continuousAt).norm.tendsto.comp ht')
    (hD.tendsto.comp ht') ?_
  filter_upwards [ht.eventually he, ht.eventually h] with y hy hb
  let u := line z.re y
  have hur : u.re = z.re := line_re _ _
  have hu : 0 ≤ u.re := hz.trans hur.ge
  change N u = (u - 1) * M u at hy
  change ‖G u * (N u / (u + 1) / (C : ℂ))‖ ≤ D u
  rw [hy, ← mul_div_assoc, ← mul_div_assoc, mul_left_comm, norm_div, norm_div, norm_mul,
    Complex.norm_of_nonneg hC.le, div_le_iff₀ hC, div_le_iff₀ (pos_norm_add_one hu), mul_comm]
  exact mul_le_mul (hb hur) (norm_sub_one_le hu) (norm_nonneg _)
    ((norm_nonneg _).trans (hb hur))

private theorem edge (hp : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ N z)
    (hM : ∀ z : ℂ, 0 ≤ z.re → N =ᶠ[𝓝[≠] z] fun u => (u - 1) * M u)
    {C : ℝ} (hC : 0 < C) {a : ℝ} (ha : 0 ≤ a) (hb : ∀ u : ℂ, u.re = a → ‖M u‖ ≤ C)
    (z : ℂ) (hz : z.re = a) : ‖q N C z‖ ≤ 1 := by
  have ht := transfer hp hM hC (G := fun _ => 1) (D := fun _ => 1)
    (z := z) (ha.trans hz.ge) continuousAt_const continuousAt_const
    (Eventually.of_forall fun u hu => by simpa using hb u (hu.trans hz))
  simpa using ht

private theorem growth (hp : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ N z)
    (hM : ∀ z : ℂ, 0 ≤ z.re → N =ᶠ[𝓝[≠] z] fun u => (u - 1) * M u)
    {C : ℝ} (hC : 1 ≤ C) {G F : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hF : HasRightStripExponentialGrowth F) (he : G * M =ᶠ[codiscrete ℂ] F) :
    HasRightStripExponentialGrowth (G * q N C) := by
  intro b
  obtain ⟨A, K, T, hA, hK, hb⟩ := hF b
  refine ⟨A, K, T + 1, hA, hK, fun z hz hzb hzt => ?_⟩
  refine transfer hp hM (zero_lt_one.trans_le hC) (G := G)
    (D := fun u => A * Real.exp (K * |u.im|)) hz hG.continuous.continuousAt
    (by fun_prop) ?_
  have hgt : ∀ᶠ u : ℂ in 𝓝[≠] z, T < |u.im| :=
    (Complex.continuous_im.abs.continuousAt.eventually (lt_mem_nhds (by linarith : T < |z.im|))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hgt, eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp he z] with u hu heu
  intro hr
  change ‖(G * M) u‖ ≤ _
  rw [heu]
  exact (hb u (hz.trans hr.ge) (hr.le.trans hzb) hu.le).trans
    (le_mul_of_one_le_right (by positivity) hC)

end QuotientContour

open QuotientContour

/-- The possible simple pole costs at most one power of height on the strip. -/
theorem HasRightQuotientGrowth.linear_bound (hg : HasRightQuotientGrowth M)
    (hp : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ N z)
    (hM : ∀ z : ℂ, 0 ≤ z.re → N =ᶠ[𝓝[≠] z] fun u => (u - 1) * M u)
    {a : ℝ} (ha₀ : 0 < a) {B D : ℝ}
    (hb : ∀ z : ℂ, z.re = 0 → ‖M z‖ ≤ B) (hD : ∀ z : ℂ, z.re = a → ‖M z‖ ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : ℂ, z.re ∈ Icc 0 a → ‖N z‖ ≤ L * (1 + |z.im|) := by
  obtain ⟨G, F, hG, hn, hGg, hF, he⟩ := hg
  let C := max 1 (max B D)
  have hC : 1 ≤ C := le_max_left _ _
  have hCp := zero_lt_one.trans_le hC
  have hl := edge hp hM hCp (a := 0) le_rfl fun z hz =>
    (hb z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hr' := edge hp hM hCp ha₀.le fun z hz =>
    (hD z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C * (a + 1), by positivity, fun z hz => ?_⟩
  have hq := norm_le_on_verticalStrip_of_rightQuotient hG (analytic_q hp C) hn hGg
    (growth hp hM hC hG hF he) ha₀ hl hr' z hz.1 hz.2
  rw [q, norm_div, norm_div, Complex.norm_of_nonneg hCp.le, div_le_iff₀ hCp, one_mul,
    div_le_iff₀ (pos_norm_add_one hz.1)] at hq
  have hd : ‖z + 1‖ ≤ (a + 1) * (1 + |z.im|) := by
    have ht := Complex.norm_le_abs_re_add_abs_im (z + 1)
    simp only [add_re, one_re, add_im, one_im, add_zero,
      abs_of_nonneg (by linarith [hz.1] : 0 ≤ z.re + 1)] at ht
    nlinarith [mul_nonneg ha₀.le (abs_nonneg z.im), hz.2]
  rw [mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left hd hCp.le)

end Langlands.ComplexAnalysis
