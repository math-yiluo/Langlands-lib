import Langlands.Global.GeneralLinearResidualBlockSwapContourDecay
import Langlands.LocalFactor.Archimedean.GammaStripGrowth
import Mathlib.Analysis.Complex.PhragmenLindelof

/-! # Interpolation of polynomial bounds for the cleared two-block pairing -/

noncomputable section

open Asymptotics Complex Filter Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.LocalFactor.Archimedean (HasStripExponentialGrowth)

/-- An eventual exponential majorant in the imaginary part on a fixed
closed vertical strip. -/
def HasExponentialGrowthOnVerticalStrip (b a : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ C K T : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ z : ℂ, z.re ∈ Icc b a →
    T ≤ |z.im| → ‖g z‖ ≤ C * Real.exp (K * |z.im|)

theorem _root_.Langlands.LocalFactor.Archimedean.HasStripExponentialGrowth.on_verticalStrip
    {g : ℂ → ℂ} (hg : HasStripExponentialGrowth g) (b a : ℝ) :
    HasExponentialGrowthOnVerticalStrip b a g := by
  obtain ⟨C, K, T, hC, hK, h⟩ := hg b a
  exact ⟨C, K, T, hC, hK, fun z hz => h z hz.1 hz.2⟩

private theorem one_le_norm_shift {b : ℝ} {z : ℂ} (hz : b ≤ z.re) :
    1 ≤ ‖z - (b : ℂ) + 1‖ := by
  have hr := Complex.re_le_norm (z - (b : ℂ) + 1)
  simp only [add_re, sub_re, ofReal_re, one_re] at hr
  linarith

private theorem one_add_abs_im_le_two_mul_norm_shift {b : ℝ} {z : ℂ} (hz : b ≤ z.re) :
    1 + |z.im| ≤ 2 * ‖z - (b : ℂ) + 1‖ := by
  have hi := Complex.abs_im_le_norm (z - (b : ℂ) + 1)
  simp only [add_im, sub_im, ofReal_im, one_im, sub_zero, add_zero] at hi
  linarith [one_le_norm_shift hz]

private theorem norm_shift_le_mul_of_mem_Icc {b a : ℝ} {z : ℂ} (hz : z.re ∈ Icc b a) :
    ‖z - (b : ℂ) + 1‖ ≤ (a - b + 1) * (1 + |z.im|) := by
  have h := Complex.norm_le_abs_re_add_abs_im (z - (b : ℂ) + 1)
  simp only [add_re, sub_re, ofReal_re, one_re, add_im, sub_im, ofReal_im, one_im,
    sub_zero, add_zero] at h
  rw [abs_of_nonneg (by linarith [hz.1] : 0 ≤ z.re - b + 1)] at h
  have hA : 0 ≤ a - b := sub_nonneg.mpr (hz.1.trans hz.2)
  nlinarith [mul_nonneg hA (abs_nonneg z.im), hz.2]

private theorem isBigO_of_verticalStrip_exponential {g : ℂ → ℂ} {b a c : ℝ} (hc : 0 < c)
    (hg : HasExponentialGrowthOnVerticalStrip b a g) :
    ∃ B, g =O[comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo b a)]
      fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
  obtain ⟨C, K, T, hC, hK, h⟩ := hg
  refine ⟨K / c, IsBigO.of_bound C ?_⟩
  have hT : ∀ᶠ z : ℂ in comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo b a), T ≤ |z.im| := by
    apply (eventually_comap.mpr ?_).filter_mono inf_le_left
    filter_upwards [eventually_ge_atTop T] with y hy z hzy
    change |z.im| = y at hzy
    rwa [hzy]
  have hs : ∀ᶠ z : ℂ in comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo b a), re z ∈ Ioo b a :=
    (eventually_mem_principal (re ⁻¹' Ioo b a)).filter_mono inf_le_right
  filter_upwards [hT, hs] with z hz hzs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  apply (h z (Ioo_subset_Icc_self hzs) hz).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  calc
    K * |z.im| = (K / c) * (c * |z.im|) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c * |z.im|)])
      (div_nonneg hK hc.le)

set_option maxHeartbeats 850000 in
/-- Polynomial growth on the two boundary lines and exponential growth in
the strip imply a polynomial bound throughout the strip by
Phragmén–Lindelöf. -/
theorem HasPolynomialGrowthOnVerticalStrip.of_boundary
    {g : ℂ → ℂ} {b a : ℝ} (hba : b < a)
    (hhol : ∀ z : ℂ, z.re ∈ Icc b a → AnalyticAt ℂ g z)
    (hg : HasExponentialGrowthOnVerticalStrip b a g)
    (hb : HasPolynomialGrowthOnVerticalStrip b b g)
    (ha : HasPolynomialGrowthOnVerticalStrip a a g) :
    HasPolynomialGrowthOnVerticalStrip b a g := by
  obtain ⟨Cb, pb, hCb, hb⟩ := hb
  obtain ⟨Ca, pa, hCa, ha⟩ := ha
  let C := max Cb Ca
  let p := max pb pa
  have hC : 0 ≤ C := hCb.trans (le_max_left _ _)
  let d (z : ℂ) := z - (b : ℂ) + 1
  let q (z : ℂ) := g z / d z ^ p
  have hd {z : ℂ} (hz : b ≤ z.re) : 1 ≤ ‖d z‖ ^ p := one_le_pow₀ (one_le_norm_shift hz)
  have hqhol (z : ℂ) (hz : z.re ∈ Icc b a) : AnalyticAt ℂ q z := by
    have hd₀ : d z ^ p ≠ 0 := by
      intro he
      have h := hd hz.1
      rw [← norm_pow, he, norm_zero] at h
      norm_num at h
    exact (hhol z hz).div (by dsimp only [d]; fun_prop) hd₀
  have hdiff : DiffContOnCl ℂ q (re ⁻¹' Ioo b a) := by
    have hcl : closure (re ⁻¹' Ioo b a) ⊆ re ⁻¹' Icc b a :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
    exact ⟨fun z hz => (hqhol z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt,
      fun z hz => (hqhol z (hcl hz)).continuousAt.continuousWithinAt⟩
  have hExp : HasExponentialGrowthOnVerticalStrip b a q := by
    obtain ⟨A, K, T, hA, hK, h⟩ := hg
    refine ⟨A, K, T, hA, hK, fun z hz hzT => ?_⟩
    change ‖g z / d z ^ p‖ ≤ _
    rw [norm_div, norm_pow]
    exact (div_le_self (norm_nonneg _) (hd hz.1)).trans (h z hz hzT)
  have hEdge (c D : ℝ) (m : ℕ) (hbc : b ≤ c) (hDC : D ≤ C) (hmp : m ≤ p)
      (hc : ∀ z : ℂ, z.re ∈ Icc c c → ‖g z‖ ≤ D * (1 + |z.im|) ^ m)
      (z : ℂ) (hz : z.re = c) : ‖q z‖ ≤ C * 2 ^ p := by
    have hzb : b ≤ z.re := hz ▸ hbc
    have h₀ : 0 < ‖d z‖ ^ p := zero_lt_one.trans_le (hd hzb)
    have hpow : (1 + |z.im|) ^ m ≤ (2 * ‖d z‖) ^ p :=
      (pow_le_pow_right₀ (by simp) hmp).trans
        (pow_le_pow_left₀ (by positivity) (one_add_abs_im_le_two_mul_norm_shift hzb) _)
    change ‖g z / d z ^ p‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ h₀, mul_assoc C, ← mul_pow]
    exact (hc z ⟨hz.ge, hz.le⟩).trans
      (mul_le_mul hDC hpow (by positivity) hC)
  let c := Real.pi / (2 * (a - b))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c < Real.pi / (a - b) := by
    dsimp only [c]
    apply div_lt_div_of_pos_left Real.pi_pos (sub_pos.mpr hba)
    linarith
  obtain ⟨B, hB⟩ := isBigO_of_verticalStrip_exponential hc hExp
  have hbound (z : ℂ) (hz : z.re ∈ Icc b a) : ‖q z‖ ≤ C * 2 ^ p :=
    PhragmenLindelof.vertical_strip hdiff ⟨c, hc', B, hB⟩
      (hEdge b Cb pb le_rfl (le_max_left _ _) (le_max_left _ _) hb)
      (hEdge a Ca pa hba.le (le_max_right _ _) (le_max_right _ _) ha) hz.1 hz.2
  refine ⟨C * 2 ^ p * (a - b + 1) ^ p, p, by positivity, fun z hz => ?_⟩
  have hpow : ‖d z‖ ^ p ≤ ((a - b + 1) * (1 + |z.im|)) ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_shift_le_mul_of_mem_Icc hz) _
  have hdiv := hbound z hz
  change ‖g z / d z ^ p‖ ≤ _ at hdiv
  rw [norm_div, norm_pow, div_le_iff₀ (zero_lt_one.trans_le (hd hz.1))] at hdiv
  calc
    _ ≤ C * 2 ^ p * ‖d z‖ ^ p := hdiv
    _ ≤ C * 2 ^ p * ((a - b + 1) * (1 + |z.im|)) ^ p :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The strip bound can be applied directly to a meromorphic pairing with the
right half-plane pole profile after clearing its possible simple pole. -/
theorem HasRightHalfPlanePoleProfile.numerator_polynomialGrowthOnVerticalStrip
    {M : ℂ → ℂ} {cond : Prop} (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M)
    {b a : ℝ} (hb₀ : 0 ≤ b) (hba : b < a)
    (hg : HasExponentialGrowthOnVerticalStrip b a (rightHalfPlanePoleNumerator M))
    (hb : HasPolynomialGrowthOnVerticalStrip b b (rightHalfPlanePoleNumerator M))
    (ha : HasPolynomialGrowthOnVerticalStrip a a (rightHalfPlanePoleNumerator M)) :
    HasPolynomialGrowthOnVerticalStrip b a (rightHalfPlanePoleNumerator M) :=
  HasPolynomialGrowthOnVerticalStrip.of_boundary hba
    (fun _ hz => hp.analyticAt_numerator hM (hb₀.trans hz.1)) hg hb ha

end Langlands.Global.CuspidalPairEisenstein
