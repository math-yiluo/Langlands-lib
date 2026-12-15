import Langlands.Covering.KazhdanPatterson.KPArchRadialTransfer

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter
namespace Langlands.KazhdanPatterson.KPArchRadial

/-- The doubled-angle substitution for a real normalized orbit of target trace `t`. -/
def halfSub (t u : ℝ) : ℝ := u * √(u ^ 2 + 2 * t)

/-- Length of the pair consisting of trace and skew entry. -/
def polarLength (t w : ℝ) : ℝ := √(t ^ 2 + w ^ 2)

/-- Nonnegative branch of the half-angle factor divided by the radial normalization. -/
def halfWeight (t w : ℝ) : ℝ := √(polarLength t w + t) / (2 * polarLength t w)

/-- Transfer of a radial profile in trace and skew coordinates. -/
def halfProfile (f : ℝ → ℂ) (t w : ℝ) : ℂ := halfWeight t w • f (polarLength t w - 2)

theorem polarLength_halfSub {t u : ℝ} (h : 0 ≤ u ^ 2 + 2 * t) :
    polarLength t (halfSub t u) = u ^ 2 + t := by
  have hp : 0 ≤ u ^ 2 + t := by nlinarith
  rw [polarLength, halfSub, mul_pow, Real.sq_sqrt h,
    show t ^ 2 + u ^ 2 * (u ^ 2 + 2 * t) = (u ^ 2 + t) ^ 2 by ring, Real.sqrt_sq hp]

theorem halfWeight_halfSub {t u : ℝ} (h : 0 < u ^ 2 + 2 * t) :
    (2 * (u ^ 2 + t) / √(u ^ 2 + 2 * t)) * halfWeight t (halfSub t u) = 1 := by
  have hp : 0 < u ^ 2 + t := by nlinarith
  rw [halfWeight, polarLength_halfSub h.le, show u ^ 2 + t + t = u ^ 2 + 2 * t by ring]
  have hr := Real.sqrt_pos.mpr h
  field_simp

theorem halfSub_deriv {t u : ℝ} (h : 0 < u ^ 2 + 2 * t) :
    HasDerivAt (halfSub t) (2 * (u ^ 2 + t) / √(u ^ 2 + 2 * t)) u := by
  have hr := Real.sqrt_pos.mpr h
  convert (hasDerivAt_id' u).mul (((hasDerivAt_pow 2 u).add_const (2 * t)).sqrt h.ne') using 1 <;> try rfl
  simp only [Nat.reduceSub, pow_one]
  field_simp
  norm_num
  nlinarith [Real.sq_sqrt h.le]

theorem halfSub_strictMono {t r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ r ^ 2 + 2 * t) :
    StrictMonoOn (halfSub t) (Ici r) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hr.trans hx
  have hsq : x ^ 2 < y ^ 2 := by gcongr
  have hy' : 0 < y ^ 2 + 2 * t := by
    have h : r ^ 2 ≤ x ^ 2 := by gcongr; exact hx
    linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_left hsq.le _)) hx')
    (mul_lt_mul_of_pos_right hxy (Real.sqrt_pos.mpr hy'))

theorem halfProfile_integral {t r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ r ^ 2 + 2 * t) (f : ℝ → ℂ) :
    (∫ w in Ioi (halfSub t r), halfProfile f t w) = ∫ u in Ioi r, f (u ^ 2 + t - 2) := by
  have hm := halfSub_strictMono hr ht
  have hc : Continuous (halfSub t) := by unfold halfSub; fun_prop
  have htop : Tendsto (halfSub t) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ (2 * t) (tendsto_pow_atTop (by decide : 2 ≠ 0))))
  have hp (u : ℝ) (hu : u ∈ Ioi r) : 0 < u ^ 2 + 2 * t := by
    have h : r ^ 2 < u ^ 2 := by gcongr; exact hu
    linarith
  rw [← hc.continuousOn.image_Ioi_of_strictMonoOn hm htop,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun u hu => (halfSub_deriv (hp u hu)).hasDerivWithinAt)
      (hm.monotoneOn.mono Ioi_subset_Ici_self)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only [halfProfile]
  rw [smul_smul, halfWeight_halfSub (hp u hu), one_smul, polarLength_halfSub (hp u hu).le]

theorem halfProfile_split (t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℂ) (ν : Measure ℝ) [ν.IsAddHaarMeasure] :
    (∫ w, halfProfile f t w ∂ν) = ∫ u, f (u ^ 2 + t - 2) ∂ν := by
  have he (w : ℝ) : halfProfile f t w = halfProfile f t ‖w‖ := by
    simp [halfProfile, halfWeight, polarLength, Real.norm_eq_abs]
  have hi := halfProfile_integral (t := t) (le_refl 0) (by positivity) f
  rw [show halfSub t 0 = 0 by simp [halfSub]] at hi
  conv_lhs => arg 2; ext w; rw [he w]
  conv_rhs => arg 2; ext u; rw [← sq_abs u, ← Real.norm_eq_abs]
  rw [integral_fun_norm_addHaar ν (halfProfile f t),
    integral_fun_norm_addHaar ν (fun u => f (u ^ 2 + t - 2))]
  simp only [Module.finrank_self, Nat.sub_self, pow_zero, one_smul, hi]

theorem halfProfile_elliptic (s : ℝ) (hs : s ^ 2 ≤ 4) (f : ℝ → ℂ) :
    (∫ w in Ioi (√(4 - (s ^ 2 - 2) ^ 2)), halfProfile f (s ^ 2 - 2) w) =
      ∫ u in Ioi (√(4 - s ^ 2)), f (u ^ 2 + s ^ 2 - 4) := by
  have hr := Real.sq_sqrt (sub_nonneg.mpr hs)
  have ht : (√(4 - s ^ 2)) ^ 2 + 2 * (s ^ 2 - 2) = s ^ 2 := by rw [hr]; ring
  have he : halfSub (s ^ 2 - 2) (√(4 - s ^ 2)) = √(4 - (s ^ 2 - 2) ^ 2) := by
    rw [halfSub, ht, ← Real.sqrt_mul (sub_nonneg.mpr hs)]
    congr 1
    ring
  rw [← he, halfProfile_integral (Real.sqrt_nonneg _) (ht.symm ▸ sq_nonneg s)]
  congr 1
  ext u
  rw [show u ^ 2 + (s ^ 2 - 2) - 2 = u ^ 2 + s ^ 2 - 4 by ring]

end Langlands.KazhdanPatterson.KPArchRadial
