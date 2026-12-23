import Langlands.Covering.KazhdanPatterson.KPArchHalfAngle
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Abel inversion for radial profiles in two dimensions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.KPArchRadial
open MeasureTheory Set Real Filter Topology

/-- Upper-entry integral at squared gap `t` of a radial profile. -/
def profileAbel (f : ℝ → ℂ) (t : ℝ) : ℂ := ∫ w : ℝ, f (w ^ 2 + t)

private theorem plane_integral (f : ℝ → ℂ) (t : ℝ) :
    (∫ z : ℂ, f (‖z‖ ^ 2 + t)) = Real.pi • ∫ u in Ioi t, f u := by
  let g := fun r : ℝ => r ^ 2 + t
  have hc : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g atTop atTop :=
    tendsto_atTop_add_const_right _ t (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hm : StrictMonoOn g (Ici 0) := by
    intro x hx y _ hxy
    exact add_lt_add_left (pow_lt_pow_left₀ hxy hx (by decide : 2 ≠ 0)) _
  have hder (x : ℝ) : HasDerivAt g (2*x) x := by
    simpa [g] using ((hasDerivAt_id' x).pow 2).add_const t
  have hi : (∫ u in Ioi t, f u) = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), x • f (x^2+t) := by
    have he : g '' Ioi 0 = Ioi t := by
      rw [hc.continuousOn.image_Ioi_of_strictMonoOn hm ht]
      simp [g]
    rw [← he,integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
        (fun x _ => (hder x).hasDerivWithinAt) (hm.monotoneOn.mono Ioi_subset_Ici_self),
      ← integral_smul]
    simp only [g, smul_smul]
  have hv : volume.real (Metric.ball (0 : ℂ) 1) = Real.pi := by simp [Measure.real]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun y => f (y^2+t)), hi, hv]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, two_smul, smul_add]

theorem profileAbel_twice {f : ℝ → ℂ} (hf : Continuous f) (hk : ∀ᶠ s in atTop, f s = 0)
    (t : ℝ) : profileAbel (profileAbel f) t = Real.pi • ∫ u in Ioi t, f u := by
  let g := fun z : ℂ => f (‖z‖ ^ 2 + t)
  have hg : Continuous g := hf.comp ((continuous_norm.pow 2).add continuous_const)
  have hs : HasCompactSupport g := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
    exact (tendsto_atTop_add_const_right _ t ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_norm_cocompact_atTop (E := ℂ)))).eventually hk
  have hi := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
    (hg.integrable_of_hasCompactSupport hs (μ := volume))
  have he (p : ℝ × ℝ) : g (Complex.measurableEquivRealProd.symm p) =
      f (p.2 ^ 2 + (p.1 ^ 2 + t)) := by
    unfold g
    rw [Complex.sq_norm, Complex.normSq_apply]
    change f (p.1 * p.1 + p.2 * p.2 + t) = _
    congr 1; ring
  rw [← plane_integral, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding g]
  change _ = ∫ p, (g ∘ Complex.measurableEquivRealProd.symm) p ∂(volume.prod volume)
  rw [integral_prod _ hi]
  simp only [profileAbel, Function.comp_apply, he]

private theorem integrableOn_Ioi_zero {f : ℝ → ℂ} (hf : Continuous f)
    (hk : ∀ᶠ s in atTop, f s = 0) : IntegrableOn f (Ioi 0) := by
  have hs : HasCompactSupport (fun x : ℝ => f ‖x‖) := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
    exact (tendsto_norm_cocompact_atTop (E := ℝ)).eventually hk
  apply ((hf.comp continuous_norm).integrable_of_hasCompactSupport hs).integrableOn.congr_fun
    _ measurableSet_Ioi
  intro x hx
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (mem_Ioi.mp hx)]

/-- Equality of all nonnegative upper-entry integrals determines the profile
on the closed half-line. -/
theorem profileAbel_injective {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hk : ∀ᶠ s in atTop, f s = 0) (hl : ∀ᶠ s in atTop, g s = 0)
    (h : EqOn (profileAbel f) (profileAbel g) (Ici 0)) : EqOn f g (Ici 0) := by
  have hi (t : ℝ) (ht : 0 ≤ t) : (∫ u in Ioi t, f u) = ∫ u in Ioi t, g u := by
    apply smul_right_injective ℂ Real.pi_pos.ne'
    change Real.pi • (∫ u in Ioi t, f u) = Real.pi • ∫ u in Ioi t, g u
    rw [← profileAbel_twice hf hk, ← profileAbel_twice hg hl]
    apply integral_congr_ae
    filter_upwards with w
    exact h (show 0 ≤ w ^ 2 + t by positivity)
  have he (x : ℝ) (hx : 0 ≤ x) : (∫ u in (0 : ℝ)..x, f u) = ∫ u in (0 : ℝ)..x, g u := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_Ioi_zero hf hk) hx,
      ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_Ioi_zero hg hl) hx, hi 0 le_rfl, hi x hx]
  rw [← closure_Ioi (a := (0 : ℝ))]
  refine Set.EqOn.closure (s := Ioi 0) ?_ hf hg
  intro x hx
  have hd {u : ℝ → ℂ} (hu : Continuous u) := intervalIntegral.integral_hasDerivAt_right
    (hu.intervalIntegrable (0 : ℝ) x) hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  refine (hd hf).unique ((hd hg).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using he y (mem_Ioi.mp hy).le

/-- Agreement of the split integrals after the half-angle substitution
identifies the two radial profiles at every nonnegative argument. -/
theorem eqOn_of_halfProfile_split {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hk : ∀ᶠ s in atTop, f s = 0) (hl : ∀ᶠ s in atTop, g s = 0)
    (h : ∀ t : ℝ, 2 ≤ t → (∫ w, halfProfile g t w) = ∫ u : ℝ, f (u ^ 2 + t - 2)) :
    EqOn g f (Ici 0) := by
  apply profileAbel_injective hg hf hl hk
  intro x hx
  have hx' := mem_Ici.mp hx
  have he := h (x + 2) (by linarith)
  rw [halfProfile_split _ (by positivity)] at he
  simp only [← add_assoc, add_sub_cancel_right] at he
  exact he

theorem halfProfile_elliptic_of_split {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hk : ∀ᶠ s in atTop, f s = 0) (hl : ∀ᶠ s in atTop, g s = 0)
    (h : ∀ t : ℝ, 2 ≤ t → (∫ w, halfProfile g t w) = ∫ u : ℝ, f (u ^ 2 + t - 2))
    (s : ℝ) (hs : s ^ 2 ≤ 4) :
    (∫ w in Ioi (√(4 - (s ^ 2 - 2) ^ 2)), halfProfile g (s ^ 2 - 2) w) =
      ∫ u in Ioi (√(4 - s ^ 2)), f (u ^ 2 + s ^ 2 - 4) := by
  rw [halfProfile_elliptic s hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' := pow_le_pow_left₀ (Real.sqrt_nonneg _) (mem_Ioi.mp hu).le 2
  rw [Real.sq_sqrt (sub_nonneg.mpr hs)] at hu'
  exact eqOn_of_halfProfile_split hf hg hk hl h (show 0 ≤ u ^ 2 + s ^ 2 - 4 by linarith)

end Langlands.KazhdanPatterson.KPArchRadial
