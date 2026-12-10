import Langlands.Covering.KazhdanPatterson.KPRealHalfAngle

/-! # Normalized Fourier coefficients of the centered half-integer real angle integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

/-- The normalized centered real angle coefficient of frequency `k - 1/2`.
    Two starting frequencies are needed because the angle recurrence advances by two. -/
def kpRealHalfAngleScalar : ℕ → ℂ → ℂ
  | 0, _ => (Real.sqrt 2 : ℝ)
  | 1, _ => (Real.sqrt 2 : ℝ)
  | k + 2, u =>
    ((u - ((k : ℂ) + 1 / 2)) / (u + ((k : ℂ) + 1 / 2))) * kpRealHalfAngleScalar k u

private theorem half_angle_step_den_ne_zero (k : ℕ) {u : ℂ} (hu : -(1 / 2 : ℝ) < u.re) :
    u + ((k : ℂ) + 1 / 2) ≠ 0 := by
  have hr : 0 < (u + ((k : ℂ) + 1 / 2)).re := by
    rw [Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  intro h
  rw [h, Complex.zero_re] at hr
  exact (lt_irrefl 0) hr

theorem differentiableOn_kpRealHalfAngleScalar (k : ℕ) :
    DifferentiableOn ℂ (kpRealHalfAngleScalar k) {u | -(1 / 2 : ℝ) < u.re} := by
  induction k using Nat.twoStepInduction with
  | zero => exact differentiableOn_const _
  | one => exact differentiableOn_const _
  | more k ih _ =>
    apply DifferentiableOn.mul _ ih
    exact ((differentiable_id.sub_const _).differentiableOn.div
      (differentiable_id.add_const _).differentiableOn
      (fun _ hu ↦ half_angle_step_den_ne_zero k hu))

/-- The scalar is the normalized centered integral on the convergence half-plane. -/
theorem kpRealCenteredAngleIntegral_eq_halfAngleScalar (k : ℕ) {u : ℂ} (hu : 1 < u.re) :
    kpRealCenteredAngleIntegral ((k : ℝ) - 1 / 2) u =
      kpRealHalfAngleScalar k u * (Complex.Gammaℝ (2 * u) / Complex.Gammaℝ (1 + 2 * u)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simpa [kpRealHalfAngleScalar, kpRealCenteredAngleIntegral_neg] using
      kpRealCenteredAngleIntegral_half hu
  | one =>
    have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simpa only [Nat.cast_one, h, kpRealHalfAngleScalar] using kpRealCenteredAngleIntegral_half hu
  | more k ih _ =>
    have hden := half_angle_step_den_ne_zero k (u := u) (by linarith)
    have h := kpRealCenteredAngleIntegral_add_two ((k : ℝ) - 1 / 2) hu
    rw [show (k : ℝ) - 1 / 2 + 2 = ((k + 2 : ℕ) : ℝ) - 1 / 2 by push_cast; ring] at h
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] at h
    rw [show u + ((k : ℂ) - 1 / 2) + 1 = u + ((k : ℂ) + 1 / 2) by ring,
      show u - ((k : ℂ) - 1 / 2) - 1 = u - ((k : ℂ) + 1 / 2) by ring, ih] at h
    apply (mul_left_cancel₀ hden)
    rw [h, kpRealHalfAngleScalar]
    simp only [← mul_assoc, mul_div_cancel₀ _ hden]

/-- At opposite parameters in the common strip, the product of the normalized
    centered coefficients is independent of the half-integer frequency. -/
theorem kpRealHalfAngleScalar_mul_neg (k : ℕ) {u : ℂ} (hl : -(1 / 2 : ℝ) < u.re)
    (hr : u.re < 1 / 2) : kpRealHalfAngleScalar k u * kpRealHalfAngleScalar k (-u) = 2 := by
  have hbase : (↑(Real.sqrt (2 : ℝ)) : ℂ) * (↑(Real.sqrt (2 : ℝ)) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  induction k using Nat.twoStepInduction with
  | zero => exact hbase
  | one => exact hbase
  | more k ih _ =>
    have hden := half_angle_step_den_ne_zero k hl
    have hden' := half_angle_step_den_ne_zero k (u := -u) (by simp; linarith)
    have hratio :
        (u - ((k : ℂ) + 1 / 2)) / (u + ((k : ℂ) + 1 / 2)) *
          ((-u - ((k : ℂ) + 1 / 2)) / (-u + ((k : ℂ) + 1 / 2))) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hden hden')]
      ring
    simp only [kpRealHalfAngleScalar]
    rw [mul_mul_mul_comm, ih, hratio, one_mul]

end Langlands.KazhdanPatterson
