import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Centered real angle integrals at half-integer frequencies -/

noncomputable section

open MeasureTheory Set
open scoped Real

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

private def centeredAngleIntegrand (t : ℝ) (u : ℂ) (x : ℝ) : ℂ :=
  (Real.cos x : ℂ) ^ (u - 1) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)

/-- The real angle integral centered at zero with frequency `t` and exponent `u - 1`. -/
def kpRealCenteredAngleIntegral (t : ℝ) (u : ℂ) : ℂ :=
  ∫ x in -(π / 2)..(π / 2), centeredAngleIntegrand t u x

private theorem continuous_centeredAngleIntegrand (t : ℝ) {u : ℂ} (hu : 1 < u.re) :
    Continuous (centeredAngleIntegrand t u) := by
  have h : 0 < (u - 1).re := by simpa using sub_pos.mpr hu
  exact (Complex.continuous_ofReal_cpow_const h).comp Real.continuous_cos |>.mul (by fun_prop)

private theorem centeredAngleIntegrand_comp_neg (t : ℝ) (u : ℂ) (x : ℝ) :
    centeredAngleIntegrand t u (-x) = centeredAngleIntegrand (-t) u x := by
  simp [centeredAngleIntegrand]

theorem kpRealCenteredAngleIntegral_neg (t : ℝ) (u : ℂ) :
    kpRealCenteredAngleIntegral (-t) u = kpRealCenteredAngleIntegral t u := by
  simp only [kpRealCenteredAngleIntegral, ← centeredAngleIntegrand_comp_neg t u]
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg (a := -(π / 2)) (b := π / 2)
      (centeredAngleIntegrand t u))

private theorem sin_eq_sqrt_mul_half_cos {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    Real.sin x = √(1 - Real.cos x) * (√2 * Real.cos (x / 2)) := by
  have hxπ : x < π := by linarith [hx.2, Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hxπ
  have hc : 0 ≤ Real.cos (x / 2) := by
    rw [Real.cos_half (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.1, hxπ])]
    positivity
  have hright : 0 ≤ √(1 - Real.cos x) * (√2 * Real.cos (x / 2)) := by positivity
  have hsq :
      Real.sin x ^ 2 = (√(1 - Real.cos x) * (√2 * Real.cos (x / 2))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one x)),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.cos_half (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.1, hxπ]),
      Real.sq_sqrt (by linarith [Real.neg_one_le_cos x])]
    nlinarith [Real.sin_sq_add_cos_sq x]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · linarith

private theorem half_angle_beta_change (u : ℂ) :
    Complex.betaIntegral (1 / 2) u =
      ∫ x in 0..(π / 2), (√2 : ℝ) •
        ((Real.cos x : ℂ) ^ (u - 1) * (Real.cos (x / 2) : ℂ)) := by
  let F : ℝ → ℝ := fun x ↦ 1 - Real.cos x
  let g : ℝ → ℂ := fun y ↦ (y : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (y : ℂ)) ^ (u - 1)
  have hs := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := π / 2) (f := F) (f' := Real.sin) (g := g)
    (by dsimp [F]; fun_prop)
    (fun x _ ↦ by
      convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1
      simp)
    (fun x hx ↦ by
      rw [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] at hx
      exact Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos]))
  have hF0 : F 0 = 0 := by simp [F]
  have hFπ : F (π / 2) = 1 := by simp [F]
  rw [hF0, hFπ] at hs
  rw [Complex.betaIntegral, ← hs]
  apply intervalIntegral.integral_congr_uIoo
  intro x hx
  rw [uIoo_of_le Real.pi_div_two_pos.le] at hx
  have hpos : 0 < 1 - Real.cos x := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := x)
      le_rfl (by linarith [hx.2, Real.pi_pos]) hx.1
    simpa [sub_pos] using h
  have hroot : √(1 - Real.cos x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hpow : ((F x : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) =
      (↑(√(1 - Real.cos x)) : ℂ)⁻¹ := by
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_cpow hpos.le, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
      Complex.ofReal_inv]
  change Real.sin x • (((F x : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) *
    (1 - (F x : ℂ)) ^ (u - 1)) = _
  rw [hpow, show 1 - (F x : ℂ) = (Real.cos x : ℂ) by simp [F],
    sin_eq_sqrt_mul_half_cos hx]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hroot]

/-- At frequency `1/2` the centered integral equals `√2` times the quotient of
    real Deligne gamma factors. -/
theorem kpRealCenteredAngleIntegral_half {u : ℂ} (hu : 1 < u.re) :
    kpRealCenteredAngleIntegral (1 / 2) u =
      (√2 : ℝ) * (Complex.Gammaℝ (2 * u) / Complex.Gammaℝ (1 + 2 * u)) := by
  have hneg : (∫ x in -(π / 2)..(0 : ℝ), centeredAngleIntegrand (1 / 2) u x) =
      ∫ x in 0..(π / 2), centeredAngleIntegrand (-(1 / 2)) u x := by
    simpa only [centeredAngleIntegrand_comp_neg, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := π / 2)
        (centeredAngleIntegrand (1 / 2) u)).symm
  have hsum (x : ℝ) :
      centeredAngleIntegrand (-(1 / 2)) u x + centeredAngleIntegrand (1 / 2) u x =
        (2 : ℂ) * ((Real.cos x : ℂ) ^ (u - 1) * (Real.cos (x / 2) : ℂ)) := by
    simp only [centeredAngleIntegrand, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg]
    rw [show (1 / 2 : ℂ) * x * Complex.I = (x / 2) * Complex.I by ring,
      show -(1 / 2 : ℂ) * x * Complex.I = -(x / 2) * Complex.I by ring,
      ← mul_add, add_comm (Complex.exp _), ← Complex.two_cos,
      show (↑x / 2 : ℂ) = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos]
    ring
  have hBeta := half_angle_beta_change u
  simp only [Complex.real_smul, intervalIntegral.integral_const_mul] at hBeta
  have htwo : (2 : ℂ) = (↑(√(2 : ℝ)) : ℂ) * (↑(√(2 : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  have hGamma : Complex.betaIntegral (1 / 2) u =
      Complex.Gammaℝ (2 * u) / Complex.Gammaℝ (1 + 2 * u) := by
    have hu0 : 0 < u.re := by linarith
    have harg : 0 < ((1 / 2 : ℂ) + u).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith
    have hΓ := Complex.Gamma_mul_Gamma_eq_betaIntegral
      (s := (1 / 2 : ℂ)) (t := u) (by norm_num [Complex.div_ofNat_re]) hu0
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc
      Complex.betaIntegral (1 / 2) u =
          (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma u / Complex.Gamma (1 / 2 + u) := by
        rw [eq_div_iff (Complex.Gamma_ne_zero_of_re_pos harg), mul_comm,
          ← hΓ, Complex.Gamma_one_half_eq]
      _ = Complex.Gammaℝ (2 * u) / Complex.Gammaℝ (1 + 2 * u) := by
        simp only [Complex.Gammaℝ_def]
        rw [show (2 * u) / 2 = u by ring,
          show (1 + 2 * u) / 2 = 1 / 2 + u by ring,
          show -(2 * u) / 2 = (1 / 2 : ℂ) + (-(1 + 2 * u) / 2) by ring,
          Complex.cpow_add _ _ hπ]
        field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hπ),
          Complex.Gamma_ne_zero_of_re_pos harg]
  rw [kpRealCenteredAngleIntegral, ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_centeredAngleIntegrand (1 / 2) hu).intervalIntegrable _ _)
      ((continuous_centeredAngleIntegrand (1 / 2) hu).intervalIntegrable _ _), hneg,
    ← intervalIntegral.integral_add
      ((continuous_centeredAngleIntegrand (-(1 / 2)) hu).intervalIntegrable _ _)
      ((continuous_centeredAngleIntegrand (1 / 2) hu).intervalIntegrable _ _)]
  simp_rw [hsum, intervalIntegral.integral_const_mul]
  conv_lhs => rw [htwo, mul_assoc, ← hBeta, hGamma]

private theorem centeredAngleIntegrand_add_one (t : ℝ) (u : ℂ) (x : ℝ) :
    centeredAngleIntegrand (t + 1) u x =
      centeredAngleIntegrand t u x * ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) := by
  have h : ((t + 1 : ℝ) : ℂ) * x * Complex.I =
      (t : ℂ) * x * Complex.I + x * Complex.I := by push_cast; ring
  simp only [centeredAngleIntegrand, h, Complex.exp_add, Complex.exp_mul_I (x := (x : ℂ)),
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_assoc]

private theorem centeredAngleIntegrand_sub_one (t : ℝ) (u : ℂ) (x : ℝ) :
    centeredAngleIntegrand (t - 1) u x =
      centeredAngleIntegrand t u x * ((Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I) := by
  have h : ((t - 1 : ℝ) : ℂ) * x * Complex.I =
      (t : ℂ) * x * Complex.I + (-(x : ℂ)) * Complex.I := by push_cast; ring
  rw [centeredAngleIntegrand, h, Complex.exp_add, Complex.exp_mul_I (x := -(x : ℂ))]
  simp only [centeredAngleIntegrand, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, neg_mul, ← sub_eq_add_neg, mul_assoc]

/-- Integration of the derivative of `cos(x)^u exp(i(t+1)x)` gives the two-step
    recurrence for the centered integral. -/
theorem kpRealCenteredAngleIntegral_add_two (t : ℝ) {u : ℂ} (hu : 1 < u.re) :
    (u + (t : ℂ) + 1) * kpRealCenteredAngleIntegral (t + 2) u =
      (u - (t : ℂ) - 1) * kpRealCenteredAngleIntegral t u := by
  let s : ℝ := t + 1
  let e : ℝ → ℂ := fun x ↦ Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)
  let F : ℝ → ℂ := fun x ↦ (Real.cos x : ℂ) ^ u * e x
  let dF : ℝ → ℂ := fun x ↦ (Complex.I / 2) *
    ((u + (s : ℂ)) * centeredAngleIntegrand (t + 2) u x -
      (u - (s : ℂ)) * centeredAngleIntegrand t u x)
  have hu0 : 0 < u.re := by linarith
  have hune : u ≠ 0 := by intro h; simp [h] at hu0
  have hcont : Continuous F :=
    ((Complex.continuous_ofReal_cpow_const hu0).comp Real.continuous_cos).mul (by dsimp [e]; fun_prop)
  have hint : IntervalIntegrable dF volume (-(π / 2)) (π / 2) :=
    (((continuous_centeredAngleIntegrand (t + 2) hu).const_mul _).sub
      ((continuous_centeredAngleIntegrand t hu).const_mul _) |>.const_mul _).intervalIntegrable _ _
  have hderiv (x : ℝ) (hx : x ∈ Ioo (-(π / 2)) (π / 2)) : HasDerivAt F (dF x) x := by
    have hc := (Real.cos_pos_of_mem_Ioo hx).ne'
    have hpow := (hasDerivAt_ofReal_cpow_const hc hune).scomp x (Real.hasDerivAt_cos x)
    have hcast : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have he := ((hcast.const_mul (s : ℂ)).mul_const Complex.I).cexp
    convert hpow.mul he using 1
    · funext y
      rfl
    change dF x =
      ((-Real.sin x) • (u * (Real.cos x : ℂ) ^ (u - 1))) * e x +
        (Real.cos x : ℂ) ^ u * (e x * ((s : ℂ) * 1 * Complex.I))
    have hplus : t + 2 = s + 1 := by dsimp [s]; ring
    have hminus := centeredAngleIntegrand_sub_one s u x
    rw [show s - 1 = t by dsimp [s]; ring] at hminus
    have hcprod : (Real.cos x : ℂ) ^ u =
        (Real.cos x : ℂ) ^ (u - 1) * (Real.cos x : ℂ) := by
      conv_lhs => rw [← sub_add_cancel u 1]
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc), Complex.cpow_one]
    simp only [dF, hplus, centeredAngleIntegrand_add_one, hminus]
    simp only [centeredAngleIntegrand, e, hcprod, Complex.real_smul, Complex.ofReal_neg]
    linear_combination
      (((Real.cos x : ℂ) ^ (u - 1)) * Complex.exp ((s : ℂ) * x * Complex.I) *
        u * (Real.sin x : ℂ)) * Complex.I_sq
  have hzero : (∫ x in -(π / 2)..(π / 2), dF x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by linarith [Real.pi_pos]) hcont.continuousOn hderiv hint]
    simp [F, Complex.zero_cpow hune]
  rw [show (∫ x in -(π / 2)..(π / 2), dF x) =
      (Complex.I / 2) * ((u + (s : ℂ)) * kpRealCenteredAngleIntegral (t + 2) u -
        (u - (s : ℂ)) * kpRealCenteredAngleIntegral t u) by
    simp only [dF, kpRealCenteredAngleIntegral, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub
      ((continuous_centeredAngleIntegrand (t + 2) hu).intervalIntegrable _ _ |>.const_mul _)
      ((continuous_centeredAngleIntegrand t hu).intervalIntegrable _ _ |>.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]] at hzero
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by simp [Complex.I_ne_zero]))
  push_cast [s] at h
  linear_combination h

end Langlands.KazhdanPatterson
