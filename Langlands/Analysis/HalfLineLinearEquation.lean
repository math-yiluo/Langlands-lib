import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Square integrability for scalar linear equations on a ray -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

/-- Multiply a complex-valued function on the real line by `exp (-η t)`. -/
def exponentialDamp (η : ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-η * t) : ℂ) * w t

theorem continuous_exponentialDamp {w : ℝ → ℂ} (hw : Continuous w) (η : ℝ) :
    Continuous (exponentialDamp η w) :=
  (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).rexp)).mul hw

theorem norm_exponentialDamp (η : ℝ) (w : ℝ → ℂ) (t : ℝ) :
    ‖exponentialDamp η w t‖ = Real.exp (-η * t) * ‖w t‖ := by
  rw [exponentialDamp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem cross_bound (β : ℝ) (hβ : 0 < β) (u v : ℂ) :
    |2 * ⟪u, v⟫_ℝ| ≤ β * ‖u‖ ^ 2 + β⁻¹ * ‖v‖ ^ 2 := by
  have hnorm := norm_inner_le_norm (𝕜 := ℝ) u v
  rw [Real.norm_eq_abs] at hnorm
  calc
    |2 * ⟪u, v⟫_ℝ| = 2 * |⟪u, v⟫_ℝ| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ ≤ _ := by
      have h : 2 * (‖u‖ * ‖v‖) - β * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 / β := by
        apply (le_div_iff₀ hβ).mpr
        nlinarith [sq_nonneg (β * ‖u‖ - ‖v‖)]
      rw [inv_mul_eq_div]
      linarith

private theorem interval_energy {w g : ℝ → ℂ} {lam : ℂ} {β T : ℝ}
    (hg : Continuous g) (hd : ∀ t, HasDerivAt w (lam * w t + g t) t)
    (hβ : 0 < β) (hT : 1 ≤ T) :
    (lam.re ≤ -β →
      β * (∫ t in (1 : ℝ)..T, ‖w t‖ ^ 2) ≤
        ‖w 1‖ ^ 2 + β⁻¹ * (∫ t in (1 : ℝ)..T, ‖g t‖ ^ 2)) ∧
    (β ≤ lam.re →
      β * (∫ t in (1 : ℝ)..T, ‖w t‖ ^ 2) ≤
        ‖w T‖ ^ 2 + β⁻¹ * (∫ t in (1 : ℝ)..T, ‖g t‖ ^ 2)) := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let F : ℝ → ℝ := fun t => 2 * lam.re * ‖w t‖ ^ 2 + 2 * ⟪w t, g t⟫_ℝ
  have hF : Continuous F := by
    unfold F
    exact (continuous_const.mul (hw.norm.pow 2)).add (continuous_const.mul (hw.inner hg))
  have hD (t : ℝ) : HasDerivAt (fun x => ‖w x‖ ^ 2) (F t) t := by
    convert (hd t).norm_sq using 1
    rw [inner_add_right]
    have hmul : ⟪w t, lam * w t⟫_ℝ = lam.re * ‖w t‖ ^ 2 := by
      rw [real_inner_eq_re_inner ℂ, ← smul_eq_mul, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      change (lam * (↑‖w t‖ : ℂ) ^ 2).re = _
      simp [← Complex.ofReal_pow, Complex.mul_re]
    rw [hmul]
    dsimp [F]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hD t) (hF.intervalIntegrable (μ := volume) 1 T)
  have hwi := (hw.norm.pow 2).intervalIntegrable (μ := volume) 1 T
  have hgi := (hg.norm.pow 2).intervalIntegrable (μ := volume) 1 T
  constructor
  · intro hn
    have hle := intervalIntegral.integral_mono_on hT (hF.intervalIntegrable 1 T)
      ((hwi.const_mul (-β)).add (hgi.const_mul β⁻¹)) fun t _ => show
        F t ≤ -β * ‖w t‖ ^ 2 + β⁻¹ * ‖g t‖ ^ 2 by
      have hlam := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖w t‖)
      have hb := (abs_le.mp (cross_bound β hβ (w t) (g t))).2
      change 2 * lam.re * ‖w t‖ ^ 2 + 2 * ⟪w t, g t⟫_ℝ ≤ _
      linarith only [hlam, hb]
    rw [hFTC, intervalIntegral.integral_add (hwi.const_mul (-β)) (hgi.const_mul β⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    change ‖w T‖ ^ 2 - ‖w 1‖ ^ 2 ≤ -β * (∫ t in (1 : ℝ)..T, ‖w t‖ ^ 2) +
      β⁻¹ * (∫ t in (1 : ℝ)..T, ‖g t‖ ^ 2) at hle
    linarith only [hle, sq_nonneg ‖w T‖]
  · intro hp
    have hle := intervalIntegral.integral_mono_on hT
      ((hwi.const_mul β).sub (hgi.const_mul β⁻¹)) (hF.intervalIntegrable 1 T) fun t _ => show
        β * ‖w t‖ ^ 2 - β⁻¹ * ‖g t‖ ^ 2 ≤ F t by
      have hlam := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖w t‖)
      have hb := (abs_le.mp (cross_bound β hβ (w t) (g t))).1
      change _ ≤ 2 * lam.re * ‖w t‖ ^ 2 + 2 * ⟪w t, g t⟫_ℝ
      linarith only [hlam, hb]
    rw [hFTC, intervalIntegral.integral_sub (hwi.const_mul β) (hgi.const_mul β⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    change β * (∫ t in (1 : ℝ)..T, ‖w t‖ ^ 2) -
      β⁻¹ * (∫ t in (1 : ℝ)..T, ‖g t‖ ^ 2) ≤ ‖w T‖ ^ 2 - ‖w 1‖ ^ 2 at hle
    linarith only [hle, sq_nonneg ‖w 1‖]

private theorem hasDerivAt_exponentialDamp {w g : ℝ → ℂ} {lam : ℂ}
    (hd : ∀ t, HasDerivAt w (lam * w t + g t) t) (η t : ℝ) :
    HasDerivAt (exponentialDamp η w)
      ((lam - (η : ℂ)) * exponentialDamp η w t + exponentialDamp η g t) t := by
  have h := (((hasDerivAt_id t).const_mul (-η)).exp)
  have he : HasDerivAt (fun s : ℝ => (Real.exp (-η * s) : ℂ))
      ((-η * Real.exp (-η * t) : ℝ) : ℂ) t := by
    simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  have heq : (lam - (η : ℂ)) * exponentialDamp η w t + exponentialDamp η g t =
      ((-η * Real.exp (-η * t) : ℝ) : ℂ) * w t +
        (Real.exp (-η * t) : ℂ) * (lam * w t + g t) := by
    simp only [exponentialDamp, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [heq]
  exact he.mul (hd t)

private theorem integrableOn_Ioi_one_of_uniform_normSq_integral {w : ℝ → ℂ}
    (hw : Continuous w) (M : ℝ)
    (hM : ∀ T : ℝ, 1 ≤ T → (∫ t in (1 : ℝ)..T, ‖w t‖ ^ 2) ≤ M) :
    IntegrableOn (fun t => ‖w t‖ ^ 2) (Ioi (1 : ℝ)) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M 1
    (fun T => ((hw.norm.pow 2).intervalIntegrable 1 T).1) tendsto_id ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w _‖)] using hM T hT

/-- A solution of `w' = lam w + g` with square-integrable continuous forcing is
square integrable on `(1, ∞)` if `lam.re ≠ 0` and the solution admits
arbitrarily small exponential bounds at arbitrarily large points. -/
theorem memLp_two_of_hasDerivAt_mul_add {w g : ℝ → ℂ} {lam : ℂ}
    (hg : Continuous g) (hLg : MemLp g 2 (volume.restrict (Ioi (1 : ℝ))))
    (hd : ∀ t, HasDerivAt w (lam * w t + g t) t) (hlam : lam.re ≠ 0)
    (hsmall : ∀ η : ℝ, 0 < η → ∀ T : ℝ, 1 ≤ T → ∃ t ≥ T, ‖w t‖ ≤ Real.exp (η * t)) :
    MemLp w 2 (volume.restrict (Ioi (1 : ℝ))) := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr
  have hg2 : IntegrableOn (fun t => ‖g t‖ ^ 2) (Ioi (1 : ℝ)) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hLg
  let C := ∫ t in Ioi (1 : ℝ), ‖g t‖ ^ 2
  have hgBound (T : ℝ) (hT : 1 ≤ T) : (∫ t in (1 : ℝ)..T, ‖g t‖ ^ 2) ≤ C := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hg2 (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => hx.1)
  rcases lt_or_gt_of_ne hlam with hn | hp
  · let β := -lam.re
    have hβ : 0 < β := neg_pos.mpr hn
    refine integrableOn_Ioi_one_of_uniform_normSq_integral hw
      ((‖w 1‖ ^ 2 + β⁻¹ * C) / β) fun T hT => ?_
    apply (le_div_iff₀ hβ).mpr
    rw [mul_comm]
    exact ((interval_energy hg hd hβ hT).1 (by simp [β])).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgBound T hT) (inv_nonneg.mpr hβ.le)))
  · let β := lam.re / 2
    have hβ : 0 < β := by dsimp [β]; positivity
    refine integrableOn_Ioi_one_of_uniform_normSq_integral hw
      (Real.exp 1 ^ 2 * ((1 + β⁻¹ * C) / β)) fun T hT => ?_
    let η := min β (1 / (T + 1))
    have hη : 0 < η := lt_min hβ (by positivity)
    have hηβ : η ≤ β := min_le_left _ _
    have hηT : η * T ≤ 1 := by
      have hT' : 0 < T + 1 := by positivity
      calc
        η * T ≤ (1 / (T + 1)) * T :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ 1 := by rw [one_div, inv_mul_eq_div]; exact (div_le_one hT').mpr (by linarith)
    obtain ⟨B, hTB, hB⟩ := hsmall η hη T hT
    have hB1 := hT.trans hTB
    let v := exponentialDamp η w
    let k := exponentialDamp η g
    have hv := continuous_exponentialDamp hw η
    have hk := continuous_exponentialDamp hg η
    have hvB : ‖v B‖ ≤ 1 := by
      calc
        ‖v B‖ = Real.exp (-η * B) * ‖w B‖ := norm_exponentialDamp η w B
        _ ≤ Real.exp (-η * B) * Real.exp (η * B) :=
          mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hkB : (∫ t in (1 : ℝ)..B, ‖k t‖ ^ 2) ≤ C := by
      refine (intervalIntegral.integral_mono_on hB1
        ((hk.norm.pow 2).intervalIntegrable 1 B) ((hg.norm.pow 2).intervalIntegrable 1 B)
        fun t ht => ?_).trans (hgBound B hB1)
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [norm_exponentialDamp]
      have hex : Real.exp (-η * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le)
          (zero_le_one.trans ht.1))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hex (norm_nonneg (g t))
    have hlamβ : β ≤ (lam - (η : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re]
      dsimp [β] at hηβ ⊢
      linarith
    have henergy := (interval_energy hk (hasDerivAt_exponentialDamp hd η) hβ hB1).2 hlamβ
    have hvBound : (∫ t in (1 : ℝ)..B, ‖v t‖ ^ 2) ≤ (1 + β⁻¹ * C) / β := by
      apply (le_div_iff₀ hβ).mpr
      rw [mul_comm]
      refine henergy.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hkB (inv_nonneg.mpr hβ.le)))
      simpa using pow_le_pow_left₀ (norm_nonneg (v B)) hvB 2
    have hvT : (∫ t in (1 : ℝ)..T, ‖v t‖ ^ 2) ≤ ∫ t in (1 : ℝ)..B, ‖v t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hB1]
      exact setIntegral_mono_set ((hv.norm.pow 2).intervalIntegrable 1 B).1
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans hTB⟩)
    have hwT := intervalIntegral.integral_mono_on hT
      ((hw.norm.pow 2).intervalIntegrable (μ := volume) 1 T)
      (((hv.norm.pow 2).intervalIntegrable 1 T).const_mul (Real.exp 1 ^ 2))
      fun t ht => show ‖w t‖ ^ 2 ≤ Real.exp 1 ^ 2 * ‖v t‖ ^ 2 by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        have hex : Real.exp (η * t) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht.2 hη.le).trans hηT)
        calc
          ‖w t‖ = Real.exp (η * t) * ‖v t‖ := by
            rw [norm_exponentialDamp, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel,
              Real.exp_zero, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hex (norm_nonneg (v t))
    rw [intervalIntegral.integral_const_mul] at hwT
    exact hwT.trans (mul_le_mul_of_nonneg_left (hvT.trans hvBound) (sq_nonneg _))

end Langlands.Analysis
