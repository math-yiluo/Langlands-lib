import Langlands.Covering.KazhdanPatterson.KPRealHalfAngleScalar
import Langlands.LocalFactor.Archimedean.Definitions
import Langlands.Representation.NormalizedIntertwining.Archimedean.SmoothRealAngleKernel

/-! # Real angle normalization on shifted half-integer Fourier modes -/

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.LocalFactor.Archimedean (gammaReal)
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier (angleIntegrand)

/-- The Fourier mode of frequency `j + 1/2` on the real double rotation cover. -/
def kpRealHalfAngleMode (j : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (((j : ℂ) + 1 / 2) * (θ : ℂ) * Complex.I)

theorem kpRealHalfAngleMode_add (j : ℤ) (θ δ : ℝ) :
    kpRealHalfAngleMode j (θ + δ) = kpRealHalfAngleMode j θ * kpRealHalfAngleMode j δ := by
  rw [kpRealHalfAngleMode, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
  rfl

private def halfAngleModeIndex : ℤ → ℕ
  | .ofNat m => m + 1
  | .negSucc m => m + 1

private theorem centered_integral_eq_modeScalar (j : ℤ) {u : ℂ} (hu : 1 < u.re) :
    kpRealCenteredAngleIntegral ((j : ℝ) + 1 / 2) u =
      kpRealHalfAngleScalar (halfAngleModeIndex j) u *
        (Complex.Gammaℝ (2 * u) / Complex.Gammaℝ (1 + 2 * u)) := by
  cases j with
  | ofNat m =>
    rw [show (Int.ofNat m : ℝ) = (m : ℝ) by exact Int.cast_natCast m,
      show (m : ℝ) + 1 / 2 = (((m + 1 : ℕ) : ℝ) - 1 / 2) by
      push_cast; ring]
    exact kpRealCenteredAngleIntegral_eq_halfAngleScalar (m + 1) hu
  | negSucc m =>
    rw [Int.cast_negSucc, show -((m + 1 : ℕ) : ℝ) + 1 / 2 = -(((m + 1 : ℕ) : ℝ) - 1 / 2) by ring,
      kpRealCenteredAngleIntegral_neg]
    exact kpRealCenteredAngleIntegral_eq_halfAngleScalar (m + 1) hu

/-- The normalized angle coefficient, with `δ` translating the input mode
    in the uncentered coordinate. -/
def kpRealHalfAngleModeScalar (j : ℤ) (δ : ℝ) (u : ℂ) : ℂ :=
  kpRealHalfAngleMode j (π / 2 + δ) * kpRealHalfAngleScalar (halfAngleModeIndex j) u

theorem differentiableOn_kpRealHalfAngleModeScalar (j : ℤ) (δ : ℝ) :
    DifferentiableOn ℂ (kpRealHalfAngleModeScalar j δ) {u | -(1 / 2 : ℝ) < u.re} :=
  (differentiableOn_kpRealHalfAngleScalar (halfAngleModeIndex j)).const_mul _

private theorem angleIntegral_eq_centered (j : ℤ) (δ : ℝ) (u : ℂ) :
    (∫ θ in Ioo 0 π, angleIntegrand (fun θ ↦ kpRealHalfAngleMode j (θ + δ)) u θ) =
      kpRealHalfAngleMode j (π / 2 + δ) *
        kpRealCenteredAngleIntegral ((j : ℝ) + 1 / 2) u := by
  let g : ℝ → ℂ := angleIntegrand (fun θ ↦ kpRealHalfAngleMode j (θ + δ)) u
  have h := intervalIntegral.integral_comp_add_right (a := -(π / 2)) (b := π / 2) g (π / 2)
  rw [neg_add_cancel, add_halves] at h
  change (∫ θ in Ioo 0 π, g θ) = _
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le, ← h,
    kpRealCenteredAngleIntegral,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change g (x + π / 2) =
    kpRealHalfAngleMode j (π / 2 + δ) *
      ((Real.cos x : ℂ) ^ (u - 1) * Complex.exp ((((j : ℝ) + 1 / 2 : ℝ) : ℂ) * x * Complex.I))
  simp only [g, angleIntegrand, Real.sin_add_pi_div_two, smul_eq_mul, add_assoc,
    kpRealHalfAngleMode_add j x]
  rw [show kpRealHalfAngleMode j x = Complex.exp (((j : ℂ) + 1 / 2) * x * Complex.I) from rfl,
    Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The normalized mode scalar satisfies the cleared gamma-factor equation
    in the convergence half-plane `1 < Re(u)`. -/
theorem kpRealHalfAngleModeScalar_spec (j : ℤ) (δ : ℝ) {u : ℂ} (hu : 1 < u.re) :
    gammaReal.denominator (1 + 2 * u) * kpRealHalfAngleModeScalar j δ u =
      gammaReal.denominator (2 * u) *
        ∫ θ in Ioo 0 π, angleIntegrand (fun θ ↦ kpRealHalfAngleMode j (θ + δ)) u θ := by
  have hΓ : Complex.Gammaℝ (2 * u) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    norm_num [Complex.mul_re]
    linarith
  rw [angleIntegral_eq_centered, centered_integral_eq_modeScalar j hu, kpRealHalfAngleModeScalar]
  change (Complex.Gammaℝ (1 + 2 * u))⁻¹ * _ = (Complex.Gammaℝ (2 * u))⁻¹ * _
  calc
    _ = (Complex.Gammaℝ (2 * u))⁻¹ * Complex.Gammaℝ (2 * u) *
        ((Complex.Gammaℝ (1 + 2 * u))⁻¹ *
          (kpRealHalfAngleMode j (π / 2 + δ) * kpRealHalfAngleScalar (halfAngleModeIndex j) u)) := by
      rw [inv_mul_cancel₀ hΓ, one_mul]
    _ = _ := by ring

/-- On the normalization half-plane the cleared equation determines the
    continued coefficient from its values on `1 < Re(u)`. -/
theorem eqOn_kpRealHalfAngleModeScalar_of_spec (j : ℤ) (δ : ℝ) {N : ℂ → ℂ}
    (hN : DifferentiableOn ℂ N {u | -(1 / 2 : ℝ) < u.re})
    (hval : ∀ u : ℂ, 1 < u.re → gammaReal.denominator (1 + 2 * u) * N u =
      gammaReal.denominator (2 * u) *
        ∫ θ in Ioo 0 π, angleIntegrand (fun θ ↦ kpRealHalfAngleMode j (θ + δ)) u θ) :
    EqOn N (kpRealHalfAngleModeScalar j δ) {u | -(1 / 2 : ℝ) < u.re} := by
  have hopen : IsOpen {u : ℂ | -(1 / 2 : ℝ) < u.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {u : ℂ | -(1 / 2 : ℝ) < u.re} :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _).isPreconnected
  have hbase : (2 : ℂ) ∈ {u : ℂ | -(1 / 2 : ℝ) < u.re} := by norm_num
  apply (hN.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_kpRealHalfAngleModeScalar j δ).analyticOnNhd hopen) hpre hbase
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {u : ℂ | (1 : ℝ) < u.re} by norm_num)] with u hu
  have hΓ : Complex.Gammaℝ (1 + 2 * u) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    norm_num [Complex.add_re, Complex.mul_re]
    change 1 < u.re at hu
    linarith
  exact mul_left_cancel₀ (inv_ne_zero hΓ)
    ((hval u hu).trans (kpRealHalfAngleModeScalar_spec j δ hu).symm)

/-- Opposite shifts `δ` and `-π-δ` give opposite centered phases. At
    opposite spectral parameters the resulting mode coefficients multiply to two. -/
theorem kpRealHalfAngleModeScalar_mul_opposite (j : ℤ) (δ : ℝ) {u : ℂ}
    (hl : -(1 / 2 : ℝ) < u.re) (hr : u.re < 1 / 2) :
    kpRealHalfAngleModeScalar j δ u * kpRealHalfAngleModeScalar j (-π - δ) (-u) = 2 := by
  rw [kpRealHalfAngleModeScalar, kpRealHalfAngleModeScalar, mul_mul_mul_comm,
    ← kpRealHalfAngleMode_add,
    show π / 2 + δ + (π / 2 + (-π - δ)) = 0 by ring,
    kpRealHalfAngleScalar_mul_neg _ hl hr]
  simp [kpRealHalfAngleMode]

end Langlands.KazhdanPatterson
