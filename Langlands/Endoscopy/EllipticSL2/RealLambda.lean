import Langlands.Endoscopy.EllipticSL2.Factors
import Langlands.Endoscopy.EllipticSL2.LocalProof
import Langlands.LocalFactor.ArchimedeanScaling
import Langlands.LocalFactor.Archimedean.RealTateProof

/-! # The real quadratic λ-factor with the positive Fourier kernel -/

noncomputable section

open MeasureTheory Langlands.LocalFactor.Archimedean Langlands.LocalFactor.RealTate
open scoped FourierTransform SchwartzMap NNReal Real

namespace Langlands.Endoscopy.EllipticSL2

/-- The odd real character of exponent zero. -/
def realNormCharacter : RealCharacterData where
  character := {
    toFun := realSign
    map_one' := by ext; simp
    map_mul' := by intro x y; ext; exact sign_mul x y
    continuous_toFun := by
      have h : Continuous (fun a : ℝˣ => (realSign a : ℂ)) := by
        simp only [coe_realSign]
        exact Complex.continuous_ofReal.comp (Units.continuous_val.div
          Units.continuous_val.abs fun a => abs_ne_zero.mpr a.ne_zero)
      rw [Units.continuous_iff]
      refine ⟨h, ?_⟩
      simpa only [Units.val_inv_eq_inv_val, Pi.inv_def] using
        h.inv₀ (fun a => (realSign a).ne_zero) }
  parity := 1
  exponent := 0
  character_eq := by
    intro a
    simp only [Fin.val_one, pow_one, Complex.cpow_zero, mul_one]
    rfl

theorem realNormCharacter_apply (d : ℝ) [Fact (¬ IsSquare d)] (a : ℝˣ) :
    (realNormCharacter.character a : ℂ) = normWeight d (a : ℝ) := by
  rw [normWeight_unit, (localStatement.2.1 d).2]
  change (realSign a : ℂ) = _
  rw [coe_realSign]
  rcases lt_or_gt_of_ne a.ne_zero with h | h
  · rw [ite_eq_right h.not_gt, abs_of_neg h, div_neg, div_self a.ne_zero]
    norm_num
  · rw [ite_eq_left h, abs_of_pos h, div_self a.ne_zero]
    norm_num

/-- Lebesgue scale for the character `x ↦ exp(2πiax)`. -/
def realHaarScale (a : ℝˣ) : ℝ≥0 := ⟨Real.sqrt |(a : ℝ)|, Real.sqrt_nonneg _⟩

theorem realHaarScale_pos (a : ℝˣ) : 0 < realHaarScale a :=
  Real.sqrt_pos.mpr (abs_pos.mpr a.ne_zero)

theorem realHaarScale_sq (a : ℝˣ) : (realHaarScale a : ℂ) ^ 2 = ((|(a : ℝ)| : ℝ) : ℂ) := by
  change (Real.sqrt |(a : ℝ)| : ℂ) ^ 2 = _
  rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]

/-- Positive Fourier transform at the specified additive character and Haar scale. -/
def realFourier (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  dilatedFourierInv f a (realHaarScale a : ℂ)

theorem realFourier_apply (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    realFourier a f y = ∫ x : ℝ, Complex.exp
      (2 * (π : ℂ) * Complex.I * (((a : ℝ) * x * y : ℝ) : ℂ)) * f x
      ∂(realScaledMeasure (realHaarScale a) (realHaarScale_pos a)).measure := by
  rw [realFourier, dilatedFourierInv_eq, realScaledMeasure_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

theorem realFourier_twice (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    realFourier a (realFourier a f) y = f (-y) := by
  let g := (𝓕⁻ f : 𝓢(ℝ, ℂ))
  let k := fun x : ℝ => Complex.exp (2 * (π : ℂ) * Complex.I * ((x * y : ℝ) : ℂ)) * g x
  have h : (∫ x, k x) = f (-y) := by
    change (∫ x : ℝ, Complex.exp (2 * (π : ℂ) * Complex.I * ((x * y : ℝ) : ℂ)) * g x) = _
    rw [← fourierInv_apply_real]
    change (𝓕 (𝓕⁻ f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) (-y) = _
    rw [FourierTransform.fourier_fourierInv_eq]
  calc
    _ = (realHaarScale a : ℂ) * ∫ x : ℝ, (realHaarScale a : ℂ) * k (a * x) := by
      rw [realFourier, dilatedFourierInv_eq]
      congr 2
      funext x
      rw [realFourier, dilatedFourierInv_apply, mul_left_comm]
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, h, Complex.real_smul,
        abs_inv, Complex.ofReal_inv, ← mul_assoc, ← sq, realHaarScale_sq,
        ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast abs_ne_zero.mpr a.ne_zero), one_mul]

/-- The real central Tate epsilon factor at the self-dual scale. -/
def realLambda (a : ℝˣ) : ℂ :=
  realNormCharacter.epsilon a (realHaarScale a) (realHaarScale_pos a) (1 / 2)

/-- The coefficient in the central functional equation for the odd zeta integral. -/
theorem realLambda_zeta (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) :
    zeta (realFourier a f) 1 (1 / 2) = realLambda a * zeta f 1 (1 / 2) := by
  have he := zeta_fourierInv_mul_Gammaℝ f 1 (u := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, Fin.val_one, pow_one, Nat.cast_one] at he
  have hΓ : Complex.Gammaℝ (1 / 2 + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have ht : zeta (𝓕⁻ f : 𝓢(ℝ, ℂ)) 1 (1 / 2) = Complex.I * zeta f 1 (1 / 2) := by
    apply mul_right_cancel₀ hΓ
    rw [he]
    ring
  rw [realFourier, zeta_dilatedFourierInv, ht, realLambda, RealCharacterData.coe_epsilon,
    show (1 / 2 - 1 : ℂ) = -(1 / 2) by norm_num]
  change _ = (realHaarScale a : ℂ) * (realSign a : ℂ) * _ * Complex.I ^ (1 : Fin 2).val * _
  rw [coe_realSign, Fin.val_one, pow_one, pow_one]
  ring

theorem realLambda_eq (d : ℝ) [Fact (¬ IsSquare d)] (a : ℝˣ) :
    realLambda a = normWeight d (a : ℝ) * Complex.I := by
  have ha : ((|(a : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr a.ne_zero
  have hs : (realHaarScale a : ℂ) = ((|(a : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    change (Real.sqrt |(a : ℝ)| : ℂ) = _
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (abs_nonneg _)]
    norm_num
  rw [realLambda, RealCharacterData.coe_epsilon, realNormCharacter_apply d, hs,
    mul_comm _ (normWeight _ _), mul_assoc (normWeight _ _), ← Complex.cpow_add _ _ ha,
    show (1 / 2 + (1 / 2 - 1) : ℂ) = 0 by norm_num, Complex.cpow_zero, mul_one]
  simp [realNormCharacter]

theorem realLambda_one : realLambda 1 = Complex.I := by
  let : Fact (¬ IsSquare (-1 : ℝ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
  simpa using realLambda_eq (-1) 1

theorem realLambda_scale (d : ℝ) [Fact (¬ IsSquare d)] (c a : ℝˣ) :
    realLambda (c * a) = normWeight d (c : ℝ) * realLambda a := by
  rw [realLambda_eq d, realLambda_eq d, Units.val_mul, normWeight_mul (localStatement.2.1 d).1,
    mul_assoc]

theorem realLambda_sq (a : ℝˣ) : realLambda a ^ 2 = -1 := by
  let : Fact (¬ IsSquare (-1 : ℝ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
  rw [realLambda_eq (-1), mul_pow, normWeight_sq a.ne_zero, one_mul, Complex.I_sq]

end Langlands.Endoscopy.EllipticSL2
