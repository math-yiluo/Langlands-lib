import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTateDensity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductProof

/-! # The scaled split-root Fourier multiplier and Tate gamma -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open Langlands.LocalFactor Archimedean Complex

private theorem cancel (ε ε' χ : ℂˣ) (c i X A B : ℂ) (ha : A⁻¹ ≠ 0) (hb : B⁻¹ ≠ 0)
    (h : ε * ε' = χ) (hx : c * X * i = (χ : ℂ)⁻¹ * (ε' : ℂ)) :
    ((ε : ℂ) * (A⁻¹ / B⁻¹)) * (c * (i * A / B * X)) = 1 := by
  have hA : A ≠ 0 := by simpa using ha
  have hB : B ≠ 0 := by simpa using hb
  calc
    _ = (ε : ℂ) * (c * X * i) := by field_simp
    _ = (χ : ℂ)⁻¹ * ((ε : ℂ) * (ε' : ℂ)) := by rw [hx]; ring
    _ = 1 := by rw [← Units.val_mul, h, inv_mul_cancel₀ χ.ne_zero]

namespace RealRoot

variable (d : RealCharacterData)

/-- The shifted strip avoids poles of both L-factors. -/
def point (s : ℂ) (h₀ : 0 < (s + d.exponent).re) (h₁ : (s + d.exponent).re < 1) :
    d.GammaRegularPoint := by
  refine ⟨s, (d.gammaRegularAt_iff s).mpr ?_⟩
  have hp : 0 ≤ (d.parity.val : ℝ) := Nat.cast_nonneg _
  constructor <;> rintro ⟨n, hn⟩ <;> have hn' := congrArg Complex.re hn <;>
    simp [add_re, sub_re] at hn' h₀ h₁ <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem kernel_character (s : ℂ) (x : ℝˣ) :
    kernel d.parity (s + d.exponent) x = (d.character x : ℂ) *
      ((|(x : ℝ)| : ℝ) : ℂ) ^ (s - 1) := by
  have hx : ((|(x : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr x.ne_zero
  simp only [kernel, RealTate.integrand, x.ne_zero, ↓reduceIte, one_mul, d.character_eq,
    mul_assoc, ← cpow_add _ _ hx]
  rw [show s + d.exponent - 1 = d.exponent + (s - 1) by ring]

/-- The multiplier evaluated at the negative frequency includes the scale of J. -/
def densityAt (a : ℝˣ) (c : NNReal) (s : ℂ) : ℂ :=
  (c : ℂ) * (multiplier d.parity (s + d.exponent) *
    kernel d.parity (1 - (s + d.exponent)) (-(a : ℝ)))

theorem gamma_density (a : ℝˣ) (c : NNReal) (hc : 0 < c) (h : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (s : d.GammaRegularPoint) :
    (d.gammaValue a c hc s : ℂ) * densityAt d a c s.val = 1 := by
  have he := realCharacter_epsilon_product d a c hc h s.val
  have ha := s.property.1
  have hb := s.property.2
  rw [d.coe_gammaValue, densityAt, multiplier]
  change (Gammaℝ (s.val + (d.exponent + d.parity.val)))⁻¹ ≠ 0 at ha
  change (Gammaℝ (1 - s.val + (-d.exponent + d.parity.val)))⁻¹ ≠ 0 at hb
  change (d.epsilon a c hc s.val : ℂ) *
    ((Gammaℝ (s.val + (d.exponent + d.parity.val)))⁻¹ /
     (Gammaℝ (1 - s.val + (-d.exponent + d.parity.val)))⁻¹) * _ = _
  have hs : 1 - (s.val + d.exponent) = 1 - s.val + -d.exponent := by ring
  rw [hs, add_assoc s.val, add_assoc (1 - s.val)]
  refine cancel _ _ _ _ _ _ _ _ ha hb he ?_
  have hk := kernel_character d.inverse (1 - s.val) (-a)
  change kernel d.parity (1 - s.val + -d.exponent) (-(a : ℝ)) = _ at hk
  have hn : (d.inverse.character (-a) : ℂ) =
      (d.character (-1) : ℂ)⁻¹ * (d.inverse.character a : ℂ) := by
    rw [← neg_one_mul a, map_mul, Units.val_mul, d.inverse_character]
    exact congrArg (fun z : ℂ => z * (d.character⁻¹ a : ℂ))
      (Units.val_inv_eq_inv_val (d.character (-1)))
  rw [hk, hn, Units.val_neg, abs_neg, d.inverse.coe_epsilon]
  change _ = _ * (_ * _ * _ * I ^ d.parity.val)
  ring

end RealRoot

namespace ComplexRoot

variable (d : ComplexCharacterData)

/-- The shifted strip avoids poles of both L-factors. -/
def point (s : ℂ) (h₀ : 0 < (s + d.exponent).re) (h₁ : (s + d.exponent).re < 1) :
    d.GammaRegularPoint := by
  refine ⟨s, (d.gammaRegularAt_iff s).mpr ?_⟩
  have hp := abs_nonneg (d.weight : ℝ)
  constructor <;> rintro ⟨n, hn⟩ <;> have hn' := congrArg Complex.re hn <;>
    simp [add_re, sub_re, div_ofNat_re] at hn' h₀ h₁ <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem kernel_character (s : ℂ) (x : ℂˣ) :
    kernel d.weight (s + d.exponent) x = (d.character x : ℂ) *
      (‖(x : ℂ)‖ : ℂ) ^ (2 * (s - 1)) := by
  have hx : (‖(x : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr x.ne_zero
  simp only [kernel, ComplexTate.integrand, ComplexTate.direction, x.ne_zero, ↓reduceIte,
    one_mul, d.character_eq, mul_assoc, ← cpow_add _ _ hx]
  rw [show 2 * (s + d.exponent) - 2 = 2 * d.exponent + 2 * (s - 1) by ring]

/-- The multiplier evaluated at the negative frequency includes the scale of J. -/
def densityAt (a : ℂˣ) (c : NNReal) (s : ℂ) : ℂ :=
  (c : ℂ) * (multiplier d.weight (s + d.exponent) *
    kernel (-d.weight) (1 - (s + d.exponent)) (-(a : ℂ)))

theorem gamma_density (a : ℂˣ) (c : NNReal) (hc : 0 < c) (h : (c : ℝ) = ‖(a : ℂ)‖)
    (s : d.GammaRegularPoint) :
    (d.gammaValue a c hc s : ℂ) * densityAt d a c s.val = 1 := by
  have he := complexCharacter_epsilon_product d a c hc h s.val
  have ha := s.property.1
  have hb := s.property.2
  rw [d.coe_gammaValue, densityAt, multiplier]
  change (Gammaℂ (s.val + (d.exponent + d.weight.natAbs / 2)))⁻¹ ≠ 0 at ha
  change (Gammaℂ (1 - s.val + (-d.exponent + (-d.weight).natAbs / 2)))⁻¹ ≠ 0 at hb
  change (d.epsilon a c hc s.val : ℂ) *
    ((Gammaℂ (s.val + (d.exponent + d.weight.natAbs / 2)))⁻¹ /
     (Gammaℂ (1 - s.val + (-d.exponent + (-d.weight).natAbs / 2)))⁻¹) * _ = _
  have hs : 1 - (s.val + d.exponent) = 1 - s.val + -d.exponent := by ring
  rw [Int.natAbs_neg] at hb
  rw [Int.natAbs_neg, hs, add_assoc s.val, add_assoc (1 - s.val)]
  refine cancel _ _ _ _ _ _ _ _ ha hb he ?_
  have hk := kernel_character d.inverse (1 - s.val) (-a)
  change kernel (-d.weight) (1 - s.val + -d.exponent) (-(a : ℂ)) = _ at hk
  have hn : (d.inverse.character (-a) : ℂ) =
      (d.character (-1) : ℂ)⁻¹ * (d.inverse.character a : ℂ) := by
    rw [← neg_one_mul a, map_mul, Units.val_mul, d.inverse_character]
    exact congrArg (fun z : ℂ => z * (d.character⁻¹ a : ℂ))
      (Units.val_inv_eq_inv_val (d.character (-1)))
  rw [hk, hn, Units.val_neg, norm_neg, d.inverse.coe_epsilon]
  have hw : d.inverse.weight.natAbs = d.weight.natAbs := Int.natAbs_neg _
  rw [hw]
  ring

end ComplexRoot
end Langlands.Endoscopy.GenericIntertwining.RootFourier
