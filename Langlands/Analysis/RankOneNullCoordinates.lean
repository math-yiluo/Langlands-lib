import Langlands.Analysis.RankOneRadialBoundary

/-! # The weak radial operator in null coordinates -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Langlands.Analysis

/-- The quadratic invariant for the three-dimensional split adjoint algebra
in null coordinates. -/
def rankOneNullQuadratic (u v y : ℝ) : ℝ := u * v + y ^ 2

/-- The wave operator dual to the quadratic invariant in null coordinates. -/
def rankOneNullWave (F : ℝ → ℝ → ℝ → ℂ) (u v y : ℝ) : ℂ :=
  4 * deriv (fun s => deriv (fun t => F s t y) v) u + deriv (deriv (F u v)) y

private theorem hasDerivAt_rankOneNullQuadratic_left (u v y : ℝ) :
    HasDerivAt (fun s => rankOneNullQuadratic s v y) v u := by
  simpa [rankOneNullQuadratic] using ((hasDerivAt_id u).mul_const v).add_const (y ^ 2)

private theorem hasDerivAt_rankOneNullQuadratic_right (u v y : ℝ) :
    HasDerivAt (fun t => rankOneNullQuadratic u t y) u v := by
  simpa [rankOneNullQuadratic] using ((hasDerivAt_id v).const_mul u).add_const (y ^ 2)

private theorem hasDerivAt_rankOneNullQuadratic_transverse (u v y : ℝ) :
    HasDerivAt (rankOneNullQuadratic u v) (2 * y) y := by
  have h : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  exact h.const_add (u * v)

private theorem rankOneNullWave_test (η ζ φ : ℝ → ℂ) (hη : ContDiff ℝ 1 η)
    (hζ : ContDiff ℝ 2 ζ) (hφ : ContDiff ℝ 2 φ) (u v y : ℝ) :
    rankOneNullWave (fun s t z => η s * ζ z * φ (rankOneNullQuadratic s t z)) u v y =
      η u * ζ y * (4 * (rankOneNullQuadratic u v y : ℂ) * deriv (deriv φ) (rankOneNullQuadratic u v y) +
        6 * deriv φ (rankOneNullQuadratic u v y)) +
      4 * (u : ℂ) * deriv η u * ζ y * deriv φ (rankOneNullQuadratic u v y) +
      4 * (y : ℂ) * η u * deriv ζ y * deriv φ (rankOneNullQuadratic u v y) +
      η u * deriv (deriv ζ) y * φ (rankOneNullQuadratic u v y) := by
  have hφd := hφ.differentiable (by norm_num)
  have hζd := hζ.differentiable (by norm_num)
  have hv (s : ℝ) :
      deriv (fun t => η s * ζ y * φ (rankOneNullQuadratic s t y)) v =
        η s * ζ y * ((s : ℂ) * deriv φ (rankOneNullQuadratic s v y)) := by
    have h := (((hφd _).hasDerivAt.scomp v
      (hasDerivAt_rankOneNullQuadratic_right s v y)).const_mul (η s * ζ y)).deriv
    simpa only [Function.comp_apply, Complex.real_smul] using h
  have hleft := (hφ.differentiable_deriv_two _).hasDerivAt.scomp u
    (hasDerivAt_rankOneNullQuadratic_left u v y)
  have hu := ((((hη.differentiable (by norm_num) u).hasDerivAt.mul_const (ζ y)).mul
    ((hasDerivAt_id u).ofReal_comp.mul hleft))).deriv
  change deriv (fun s => η s * ζ y * ((s : ℂ) * deriv φ (rankOneNullQuadratic s v y))) u = _ at hu
  have hy : deriv (fun z => η u * ζ z * φ (rankOneNullQuadratic u v z)) =
      fun z => η u * deriv ζ z * φ (rankOneNullQuadratic u v z) +
        η u * ζ z * ((2 * (z : ℂ)) * deriv φ (rankOneNullQuadratic u v z)) := by
    funext z
    have h := ((((hζd z).hasDerivAt.const_mul (η u)).mul
      ((hφd _).hasDerivAt.scomp z (hasDerivAt_rankOneNullQuadratic_transverse u v z)))).deriv
    change deriv (fun s => η u * ζ s * φ (rankOneNullQuadratic u v s)) z = _ at h
    simpa only [Function.comp_apply, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      using h
  have hright := (hφd _).hasDerivAt.scomp y
    (hasDerivAt_rankOneNullQuadratic_transverse u v y)
  have hright' := (hφ.differentiable_deriv_two _).hasDerivAt.scomp y
    (hasDerivAt_rankOneNullQuadratic_transverse u v y)
  have hycoef : HasDerivAt (fun z : ℝ => 2 * (z : ℂ)) 2 y := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id y).ofReal_comp.const_mul (2 : ℂ))
  have hyy := ((((hζ.differentiable_deriv_two y).hasDerivAt.const_mul (η u)).mul hright).add
    (((hζd y).hasDerivAt.const_mul (η u)).mul (hycoef.mul hright'))).deriv
  change deriv (fun z => η u * deriv ζ z * φ (rankOneNullQuadratic u v z) +
    η u * ζ z * (2 * (z : ℂ) * deriv φ (rankOneNullQuadratic u v z))) y = _ at hyy
  unfold rankOneNullWave
  simp_rw [hv, hy]
  rw [hu, hyy]
  simp only [Pi.mul_apply, Function.comp_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one, id_eq]
  unfold rankOneNullQuadratic
  push_cast
  ring

private theorem integral_weighted_deriv {c d : ℝ} (ζ : ℝ → ℂ) (hζ : ContDiff ℝ 1 ζ)
    (hc : ζ c = 0) (hd : ζ d = 0) :
    (∫ y in c..d, (y : ℂ) * deriv ζ y) = -(∫ y in c..d, ζ y) := by
  have hcont : Continuous (fun y : ℝ => (y : ℂ) * deriv ζ y) :=
    Complex.continuous_ofReal.mul hζ.continuous_deriv_one
  have hder (y : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ t)
      (ζ y + (y : ℂ) * deriv ζ y) y := by
    have h := (hasDerivAt_id y).ofReal_comp.mul (hζ.differentiable (by norm_num) y).hasDerivAt
    change HasDerivAt (fun t : ℝ => (t : ℂ) * ζ t) _ y at h
    simpa only [id_eq, Complex.ofReal_one, one_mul] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)
    ((hζ.continuous.add hcont).intervalIntegrable c d)
  rw [intervalIntegral.integral_add (hζ.continuous.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _), hd, hc, mul_zero, mul_zero, sub_self] at h
  linear_combination h

private theorem integral_rankOneNullWave_orbit {c d : ℝ}
    (η ζ φ : ℝ → ℂ) (hη : ContDiff ℝ 1 η) (hζ : ContDiff ℝ 2 ζ) (hφ : ContDiff ℝ 2 φ)
    (hc : ζ c = 0) (hd : ζ d = 0) (hc' : deriv ζ c = 0) (hd' : deriv ζ d = 0)
    {u : ℝ} (hu : u ≠ 0) (q : ℝ) :
    (∫ y in c..d, (↑u : ℂ)⁻¹ *
      rankOneNullWave (fun s t z => η s * ζ z * φ (rankOneNullQuadratic s t z)) u
        ((q - y ^ 2) / u) y) =
      (((↑u : ℂ)⁻¹ * η u) * rankOneRadialTranspose φ q + 4 * deriv η u * deriv φ q) *
        (∫ y in c..d, ζ y) := by
  let a := (↑u : ℂ)⁻¹ * η u
  let b := a * (rankOneRadialTranspose φ q + 4 * deriv φ q) + 4 * deriv η u * deriv φ q
  let e := 4 * a * deriv φ q
  let f := a * φ q
  have heq (y : ℝ) : (↑u : ℂ)⁻¹ *
      rankOneNullWave (fun s t z => η s * ζ z * φ (rankOneNullQuadratic s t z)) u
        ((q - y ^ 2) / u) y =
      b * ζ y + e * ((y : ℂ) * deriv ζ y) + f * deriv (deriv ζ) y := by
    have hq : rankOneNullQuadratic u ((q - y ^ 2) / u) y = q := by
      unfold rankOneNullQuadratic
      rw [mul_comm u, div_mul_cancel₀ _ hu, sub_add_cancel]
    rw [rankOneNullWave_test η ζ φ hη hζ hφ, hq]
    dsimp [a, b, e, f, rankOneRadialTranspose]
    field_simp [Complex.ofReal_ne_zero.mpr hu]
    ring
  have hζ' := hζ.deriv' (n := 1)
  have h₁ : IntervalIntegrable (fun y => b * ζ y) volume c d :=
    (continuous_const.mul hζ.continuous).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun y : ℝ => e * ((y : ℂ) * deriv ζ y)) volume c d :=
    (continuous_const.mul (Complex.continuous_ofReal.mul hζ'.continuous)).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun y => f * deriv (deriv ζ) y) volume c d :=
    (continuous_const.mul hζ'.continuous_deriv_one).intervalIntegrable _ _
  have hζ'' : ∫ y in c..d, deriv (deriv ζ) y = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun y _ => hζ.differentiable_deriv_two y)
      (hζ'.continuous_deriv_one.intervalIntegrable _ _), hc', hd', sub_self]
  simp_rw [heq]
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂]
  simp only [intervalIntegral.integral_const_mul, integral_weighted_deriv ζ
    (hζ.of_le (by norm_num)) hc hd, hζ'', mul_zero, add_zero]
  dsimp [a, b, e]
  ring

/-- Averaging the rank-one wave operator on a product test in the null chart
with positive `u` gives the formal transpose in the quadratic variable. The
test has profiles in the orbit variables and its orbit mass factors accordingly. -/
theorem integral_rankOneNullWave_eq_rankOneRadialTranspose
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (η ζ φ : ℝ → ℂ) (hη : ContDiff ℝ 1 η) (hζ : ContDiff ℝ 2 ζ) (hφ : ContDiff ℝ 2 φ)
    (hηa : η a = 0) (hηb : η b = 0) (hζc : ζ c = 0) (hζd : ζ d = 0)
    (hζc' : deriv ζ c = 0) (hζd' : deriv ζ d = 0) (q : ℝ) :
    (∫ u in a..b, ∫ y in c..d, (↑u : ℂ)⁻¹ *
      rankOneNullWave (fun s t z => η s * ζ z * φ (rankOneNullQuadratic s t z)) u
        ((q - y ^ 2) / u) y) =
      ((∫ u in a..b, (↑u : ℂ)⁻¹ * η u) * (∫ y in c..d, ζ y)) * rankOneRadialTranspose φ q := by
  have hu (u : ℝ) (h : u ∈ [[a, b]]) : u ≠ 0 := by
    rw [uIcc_of_le hab] at h
    exact (ha.trans_le h.1).ne'
  have hcont : ContinuousOn (fun u : ℝ => (↑u : ℂ)⁻¹ * η u) [[a, b]] :=
    (Complex.continuous_ofReal.continuousOn.inv₀ (fun u h => Complex.ofReal_ne_zero.mpr (hu u h))).mul
      hη.continuous.continuousOn
  have h₁ : IntervalIntegrable (fun u : ℝ => ((↑u : ℂ)⁻¹ * η u) *
      rankOneRadialTranspose φ q) volume a b := (hcont.mul continuousOn_const).intervalIntegrable
  have h₂ : IntervalIntegrable (fun u => 4 * deriv η u * deriv φ q) volume a b :=
    ((continuous_const.mul hη.continuous_deriv_one).mul continuous_const).intervalIntegrable _ _
  have hd : (∫ u in a..b, deriv η u) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun u _ => hη.differentiable (by norm_num) u)
      (hη.continuous_deriv_one.intervalIntegrable _ _), hηa, hηb, sub_self]
  calc
    _ = ∫ u in a..b, (((↑u : ℂ)⁻¹ * η u) * rankOneRadialTranspose φ q +
        4 * deriv η u * deriv φ q) * (∫ y in c..d, ζ y) := by
      apply intervalIntegral.integral_congr
      intro u h
      exact integral_rankOneNullWave_orbit η ζ φ hη hζ hφ hζc hζd hζc' hζd' (hu u h) q
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add h₁ h₂]
      simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        hd, mul_zero, zero_mul, add_zero]
      ring

end Langlands.Analysis
