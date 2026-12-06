import Langlands.Analysis.HalfLineLinearEquation
import Langlands.Shimura.Unitary.HarrisBallPolarIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # Exponential normalization of Harris radial integrals -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis

local notation "ray" => volume.restrict (Ioi (1 : ℝ))

private theorem memLp_ofReal_iff {f : ℝ → ℂ} {μ : Measure ℝ} (hf : Continuous f)
    {p : ℝ} (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) μ ↔ Integrable (fun t => ‖f t‖ ^ p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [← memLp_one_iff_integrable]
  simpa only [ENNReal.toReal_ofReal hp.le, ENNReal.div_self hp0 ENNReal.ofReal_ne_top] using
    (memLp_norm_rpow_iff (p := ENNReal.ofReal p) hf.aestronglyMeasurable hp0
      ENNReal.ofReal_ne_top).symm

/-- In the radial `L^p` test the weight on the tail can be absorbed into the function
by multiplication by `exp (2*m*t/p)`. -/
theorem memLp_harrisBallRadialMeasure_iff {m : ℕ} (hm : 0 < m)
    {f : ℝ → ℂ} (hf : Continuous f) {p : ℝ} (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) (harrisBallRadialMeasure m) ↔
      MemLp (exponentialDamp (-(2 * (m : ℝ) / p)) f) (ENNReal.ofReal p) ray := by
  have hD : Continuous (harrisBallRadialDensity m) := by
    unfold harrisBallRadialDensity
    fun_prop
  rw [memLp_ofReal_iff hf hp,
    memLp_ofReal_iff (continuous_exponentialDamp hf _) hp, harrisBallRadialMeasure,
    integrable_withDensity_iff (hD.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (t : ℝ) : ‖exponentialDamp (-(2 * (m : ℝ) / p)) f t‖ ^ p =
      ‖f t‖ ^ p * Real.exp (2 * (m : ℝ) * t) := by
    rw [norm_exponentialDamp, neg_neg, Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _),
      ← Real.exp_mul, mul_comm, show (2 * (m : ℝ) / p) * t * p = 2 * (m : ℝ) * t by
        field_simp]
  simp_rw [he, ENNReal.toReal_ofReal']
  let w : ℝ → ℝ := fun t => ‖f t‖ ^ p * max (harrisBallRadialDensity m t) 0
  let v : ℝ → ℝ := fun t => ‖f t‖ ^ p * Real.exp (2 * (m : ℝ) * t)
  change IntegrableOn w (Ioi (0 : ℝ)) ↔ IntegrableOn v (Ioi (1 : ℝ))
  have hnorm := hf.norm.rpow_const (fun _ => Or.inr hp.le)
  have hw : Continuous w := hnorm.mul (hD.max continuous_const)
  have hv : Continuous v := hnorm.mul ((continuous_const.mul continuous_id).rexp)
  obtain ⟨c, hc, hbounds⟩ := harrisBallRadialDensity_bounds hm
  have hbounds' (t : ℝ) (ht : 1 ≤ t) : c * v t ≤ w t ∧ w t ≤ v t := by
    obtain ⟨hl, hu⟩ := hbounds t ht
    have hnonneg : 0 ≤ harrisBallRadialDensity m t :=
      (mul_nonneg hc.le (Real.exp_nonneg _)).trans hl
    dsimp [w, v]
    rw [max_eq_left hnonneg, mul_left_comm c]
    exact ⟨mul_le_mul_of_nonneg_left hl (by positivity),
      mul_le_mul_of_nonneg_left hu (by positivity)⟩
  constructor
  · intro h
    have htail := h.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
    refine (htail.const_mul c⁻¹).mono' hv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [v]; positivity)]
    exact (le_inv_mul_iff₀ hc).mpr (hbounds' t ht.le).1
  · intro h
    have htail : IntegrableOn w (Ioi (1 : ℝ)) := by
      refine h.mono' hw.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [w]; positivity)]
      exact (hbounds' t ht.le).2
    have hcompact := hw.continuousOn.integrableOn_compact (μ := volume) (K := Icc (0 : ℝ) 1)
      isCompact_Icc
    refine (hcompact.union htail).mono_set fun t ht => ?_
    exact (le_or_gt t 1).elim (fun h => Or.inl ⟨ht.le, h⟩) Or.inr

/-- Radial integrability at every exponent strictly greater than two. -/
def IsHarrisBallRadiallyTempered (m : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ p : ℝ, 2 < p → MemLp f (ENNReal.ofReal p) (harrisBallRadialMeasure m)

theorem memLp_two_harrisBallRadialMeasure_iff {m : ℕ} (hm : 0 < m)
    {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (harrisBallRadialMeasure m) ↔ MemLp (exponentialDamp (-(m : ℝ)) f) 2 ray := by
  simpa only [ENNReal.ofReal_ofNat, show 2 * (m : ℝ) / 2 = m by ring] using
    memLp_harrisBallRadialMeasure_iff hm hf (p := 2) (by norm_num)

private theorem memLp_tempered_damped {m : ℕ} (hm : 0 < m) {f : ℝ → ℂ}
    (hf : Continuous f) (h : IsHarrisBallRadiallyTempered m f)
    {η : ℝ} (hη : 0 < η) (hηm : η < m) :
    MemLp (exponentialDamp (η - (m : ℝ)) f) (ENNReal.ofReal (2 * (m : ℝ) / (m - η))) ray := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp : 2 < 2 * (m : ℝ) / (m - η) := (lt_div_iff₀ (sub_pos.mpr hηm)).mpr (by linarith)
  have he : 2 * (m : ℝ) / (2 * (m : ℝ) / (m - η)) = m - η := by
    field_simp [hm'.ne', (sub_pos.mpr hηm).ne']
  simpa only [he, neg_sub] using
    (memLp_harrisBallRadialMeasure_iff hm hf (by linarith)).mp (h _ hp)

/-- A normalized tempered function admits every positive exponential bound
at arbitrarily large points of the ray. -/
theorem exists_norm_exponentialDamp_le_exp {m : ℕ} (hm : 0 < m) {f : ℝ → ℂ}
    (hf : Continuous f) (h : IsHarrisBallRadiallyTempered m f)
    (ε : ℝ) (hε : 0 < ε) (T : ℝ) (hT : 1 ≤ T) :
    ∃ t ≥ T, ‖exponentialDamp (-(m : ℝ)) f t‖ ≤ Real.exp (ε * t) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let η := min ε ((m : ℝ) / 2)
  have hη : 0 < η := lt_min hε (by positivity)
  have hηm : η < m := (min_le_right _ _).trans_lt (by linarith)
  let p := 2 * (m : ℝ) / (m - η)
  have hp : 0 < p := div_pos (by positivity) (sub_pos.mpr hηm)
  let v := exponentialDamp (η - (m : ℝ)) f
  have hv := (memLp_ofReal_iff (continuous_exponentialDamp hf _) hp).mp
    (memLp_tempered_damped hm hf h hη hηm)
  have hvT : IntegrableOn (fun t => ‖v t‖ ^ p) (Ioi T) :=
    IntegrableOn.mono_set hv (Ioi_subset_Ioi hT)
  by_contra! hfail
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi T) := by
    refine hvT.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    change T < t at ht
    have ht0 : 0 ≤ t := by linarith [ht.le]
    have hex : Real.exp (η * t) ≤ Real.exp (ε * t) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0)
    have hvt : Real.exp (η * t) * ‖v t‖ = ‖exponentialDamp (-(m : ℝ)) f t‖ := by
      rw [norm_exponentialDamp, norm_exponentialDamp, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have h1 : 1 ≤ ‖v t‖ := by
      apply le_of_mul_le_mul_left _ (Real.exp_pos (η * t))
      rw [mul_one, hvt]
      exact hex.trans (hfail t ht.le).le
    simpa only [norm_one] using Real.one_le_rpow h1 hp.le
  have hfinite := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp hconst
  simp [isFiniteMeasure_iff, Real.volume_Ioi] at hfinite

private theorem memLp_exponential_decay {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    MemLp (fun t : ℝ => (Real.exp (-a * t) : ℂ)) (ENNReal.ofReal q) ray := by
  apply (memLp_ofReal_iff (Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_id).rexp)) hq).mpr
  have he (t : ℝ) : ‖(Real.exp (-a * t) : ℂ)‖ ^ q = Real.exp (-(a * q) * t) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 1
    ring
  change IntegrableOn (fun t : ℝ => ‖(Real.exp (-a * t) : ℂ)‖ ^ q) (Ioi (1 : ℝ))
  simp_rw [he]
  exact exp_neg_integrableOn_Ioi 1 (mul_pos ha hq)

/-- Multiplying a normalized tempered function by any additional decaying
exponential puts it in `L²` on the ray. -/
theorem memLp_two_exponentialDamp_sub_of_radiallyTempered {m : ℕ} (hm : 0 < m)
    {f : ℝ → ℂ} (hf : Continuous f) (h : IsHarrisBallRadiallyTempered m f)
    {k : ℝ} (hk : 0 < k) : MemLp (exponentialDamp (k - (m : ℝ)) f) 2 ray := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let η := min (k / 2) ((m : ℝ) / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηm : η < m := (min_le_right _ _).trans_lt (by linarith)
  have hηk : η < k := (min_le_left _ _).trans_lt (by linarith)
  let p := 2 * (m : ℝ) / (m - η)
  let q := 2 * (m : ℝ) / η
  have hp : 0 < p := div_pos (by positivity) (sub_pos.mpr hηm)
  have hq : 0 < q := div_pos (by positivity) hη
  let : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 2 := by
    have hqp : Real.HolderTriple q p 2 := ⟨by
      dsimp [q, p]
      rw [inv_div, inv_div, ← add_div]
      field_simp
      ring, hq, hp⟩
    simpa only [ENNReal.ofReal_ofNat] using hqp.ennrealOfReal
  have hd := memLp_exponential_decay (sub_pos.mpr hηk) hq
  have hL : MemLp (exponentialDamp (η - (m : ℝ)) f) (ENNReal.ofReal p) ray :=
    memLp_tempered_damped hm hf h hη hηm
  have hmL : MemLp (fun t => (Real.exp (-(k - η) * t) : ℂ) *
      exponentialDamp (η - (m : ℝ)) f t) 2 ray := hd.fun_mul hL
  have heq : exponentialDamp (k - (m : ℝ)) f = fun t =>
      (Real.exp (-(k - η) * t) : ℂ) * exponentialDamp (η - (m : ℝ)) f t := by
    funext t
    simp only [exponentialDamp]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  exact heq ▸ hmL

end Langlands.Shimura
