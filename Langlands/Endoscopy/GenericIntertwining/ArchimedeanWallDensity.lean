import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallScalar
import Langlands.LocalFactor.Archimedean.RealSwapGamma

/-! # Opposite products for a single archimedean grade -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealSwapGamma Filter
open scoped _root_.Topology Real ComplexConjugate

/-- The two shifted quotients before accounting for the additive character. -/
def pairQuotient (L M : ReciprocalEntire) (w : ℂ) : ℂ :=
  (L.denominator w / L.denominator (1 + w)) *
    (M.denominator (-w) / M.denominator (1 + -w))

theorem pairQuotient_mul (L L' M M' : ReciprocalEntire) (w : ℂ) :
    pairQuotient (L.mul L') (M.mul M') w =
      pairQuotient L M w * pairQuotient L' M' w := by
  simp only [pairQuotient, ReciprocalEntire.denominator_mul, div_eq_mul_inv, mul_inv]
  ring

theorem pairQuotient_character (d : RealCharacterData) (w : ℂ) :
    pairQuotient d.lFactor d.inverse.lFactor w = realPair d.parity (w + d.exponent) := by
  let e := (d.parity.val : ℂ)
  change (Complex.Gammaℝ (w + (d.exponent + e)))⁻¹ /
      (Complex.Gammaℝ (1 + w + (d.exponent + e)))⁻¹ *
      ((Complex.Gammaℝ (-w + (-d.exponent + e)))⁻¹ /
        (Complex.Gammaℝ (1 + -w + (-d.exponent + e)))⁻¹) = _
  simp only [inv_div_inv, realPair, realStep, e]
  ring_nf

private theorem complex_step (s : ℂ) (h : gammaComplex.denominator (1 + s) ≠ 0) :
    gammaComplex.denominator s / gammaComplex.denominator (1 + s) = s / (2 * π) := by
  rw [gammaComplex_denominator_recurrence s, add_comm s 1, div_right_comm,
    mul_div_cancel_right₀ _ h]

theorem pairQuotient_complex (d : ComplexCharacterData) (w : ℂ)
    (h : d.lFactor.denominator (1 + w) ≠ 0)
    (h' : d.inverse.lFactor.denominator (1 + -w) ≠ 0) :
    pairQuotient d.lFactor d.inverse.lFactor w =
      inducedPair d.weight.natAbs (w + d.exponent) := by
  let e := (d.weight.natAbs : ℂ) / 2
  change gammaComplex.denominator (1 + w + (d.exponent + e)) ≠ 0 at h
  change gammaComplex.denominator (1 + -w + (-d.exponent + ((-d.weight).natAbs : ℂ) / 2)) ≠ 0 at h'
  change (gammaComplex.denominator (w + (d.exponent + e)) /
    gammaComplex.denominator (1 + w + (d.exponent + e))) *
      (gammaComplex.denominator (-w + (-d.exponent + ((-d.weight).natAbs : ℂ) / 2)) /
        gammaComplex.denominator (1 + -w + (-d.exponent + ((-d.weight).natAbs : ℂ) / 2))) = _
  rw [add_assoc] at h h'
  rw [add_assoc 1 w, add_assoc 1 (-w), complex_step _ h, complex_step _ h', Int.natAbs_neg]
  simp only [inducedPair, e]
  ring_nf

def realBlockDensity : RealBlock → ℂ → ℂ
  | .character d, w => realPair d.parity (w + d.exponent)
  | .induced d, w => inducedPair d.weight.natAbs (w + d.exponent)

theorem pairQuotient_realBlock (d : RealBlock) (w : ℂ)
    (h : d.lFactor.denominator (1 + w) ≠ 0)
    (h' : (dualRealBlock d).lFactor.denominator (1 + -w) ≠ 0) :
    pairQuotient d.lFactor (dualRealBlock d).lFactor w = realBlockDensity d w := by
  cases d with
  | character d => exact pairQuotient_character d w
  | induced d => exact pairQuotient_complex d w h h'

theorem pairQuotient_real (xs : List RealBlock) (w : ℂ)
    (h : (realLFactor xs).denominator (1 + w) ≠ 0)
    (h' : (realLFactor (xs.map dualRealBlock)).denominator (1 + -w) ≠ 0) :
    pairQuotient (realLFactor xs) (realLFactor (xs.map dualRealBlock)) w =
      (xs.map fun d => realBlockDensity d w).prod := by
  induction xs with
  | nil => simp [pairQuotient, ReciprocalEntire.one]
  | cons d xs ih =>
    rw [realLFactor_cons, ReciprocalEntire.denominator_mul, mul_ne_zero_iff] at h
    rw [List.map_cons, realLFactor_cons, ReciprocalEntire.denominator_mul, mul_ne_zero_iff] at h'
    rw [List.map_cons, realLFactor_cons, realLFactor_cons, pairQuotient_mul,
      pairQuotient_realBlock d w h.1 h'.1, ih h.2 h'.2, List.map_cons, List.prod_cons]

theorem pairQuotient_complexList (ds : List ComplexCharacterData) (w : ℂ)
    (h : (complexLFactor ds).denominator (1 + w) ≠ 0)
    (h' : (complexLFactor (ds.map ComplexCharacterData.inverse)).denominator (1 + -w) ≠ 0) :
    pairQuotient (complexLFactor ds) (complexLFactor (ds.map ComplexCharacterData.inverse)) w =
      (ds.map fun d => inducedPair d.weight.natAbs (w + d.exponent)).prod := by
  induction ds with
  | nil => simp [pairQuotient, ReciprocalEntire.one]
  | cons d ds ih =>
    rw [complexLFactor_cons, ReciprocalEntire.denominator_mul, mul_ne_zero_iff] at h
    rw [List.map_cons, complexLFactor_cons, ReciprocalEntire.denominator_mul, mul_ne_zero_iff] at h'
    rw [List.map_cons, complexLFactor_cons, complexLFactor_cons, pairQuotient_mul,
      pairQuotient_complex d w h.1 h'.1, ih h.2 h'.2, List.map_cons, List.prod_cons]

/-- Product over the real Weil blocks with character scale `a`. -/
def RealBlocks.density (X : RealBlocks) (a : ℝˣ) (w : ℂ) : ℂ :=
  ((|a.val| : ℝ) : ℂ)⁻¹ ^ realRank X.blocks * (X.blocks.map fun d => realBlockDensity d w).prod

/-- Product over the complex characters with character scale `a`. -/
def ComplexBlocks.density (X : ComplexBlocks) (a : ℂˣ) (w : ℂ) : ℂ :=
  (‖a.val‖ : ℂ)⁻¹ ^ (2 * X.blocks.length) *
    (X.blocks.map fun d => inducedPair d.weight.natAbs (w + d.exponent)).prod

theorem RealBlocks.arthur_mul (X : RealBlocks) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (w : ℂ)
    (h : X.factor.L.denominator (1 + w) ≠ 0)
    (h' : X.dual.factor.L.denominator (1 + -w) ≠ 0) :
    arthur (X.grade a c hc) w * arthur (X.dual.grade a c hc) (-w) = X.density a w := by
  have hr : realRank X.dual.blocks = realRank X.blocks := realRank_dual _
  rw [arthur_eq, arthur_eq, hr, mul_mul_mul_comm, ← sq, ← pow_mul, Nat.mul_comm,
    pow_mul, halfScale_sq (abs_pos.mpr a.ne_zero), density, ← pairQuotient_real X.blocks w h h']
  rfl

theorem ComplexBlocks.arthur_mul (X : ComplexBlocks) (a : ℂˣ) (c : NNReal) (hc : 0 < c) (w : ℂ)
    (h : X.factor.L.denominator (1 + w) ≠ 0)
    (h' : X.dual.factor.L.denominator (1 + -w) ≠ 0) :
    arthur (X.grade a c hc) w * arthur (X.dual.grade a c hc) (-w) = X.density a w := by
  have hr : X.dual.blocks.length = X.blocks.length := List.length_map ComplexCharacterData.inverse
  rw [arthur_eq, arthur_eq, hr, mul_mul_mul_comm, ← sq, ← pow_mul, Nat.mul_comm, density,
    ← pairQuotient_complexList X.blocks w h h']
  rfl

theorem RealBlocks.density_imaginary (X : RealBlocks) (a : ℝˣ) (c : NNReal) (hc : 0 < c)
    {w : ℂ} (hw : w.re = 0) :
    X.density a w = (‖arthur (X.grade a c hc) w‖ : ℂ) ^ 2 := by
  have h : conj w = -w := by apply Complex.ext <;> simp [hw]
  rw [← X.arthur_mul a c hc w (X.regular (by simp [hw])) (X.dual.regular (by simp [hw])),
    ← h, X.arthur_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem ComplexBlocks.density_imaginary (X : ComplexBlocks) (a : ℂˣ) (c : NNReal) (hc : 0 < c)
    {w : ℂ} (hw : w.re = 0) :
    X.density a w = (‖arthur (X.grade a c hc) w‖ : ℂ) ^ 2 := by
  have h : conj w = -w := by apply Complex.ext <;> simp [hw]
  rw [← X.arthur_mul a c hc w (X.regular (by simp [hw])) (X.dual.regular (by simp [hw])),
    ← h, X.arthur_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

section Reflection

open Complex
local notation "D" => gammaReal.denominator

private theorem cos_reflection (z : ℂ) :
    D (1 + z) * D (1 - z) = cos (π * z / 2) := by
  change (Gammaℝ (1 + z))⁻¹ * (Gammaℝ (1 - z))⁻¹ = _
  rw [mul_comm, ← mul_inv, Gammaℝ_one_sub_mul_Gammaℝ_one_add, inv_inv]

private theorem sin_reflection (z : ℂ) : D z * D (2 - z) = sin (π * z / 2) := by
  have h := cos_reflection (1 - z)
  rw [show 1 + (1 - z) = 2 - z by ring, sub_sub_cancel,
    show (π : ℂ) * (1 - z) / 2 = π / 2 - π * z / 2 by ring, cos_pi_div_two_sub, mul_comm] at h
  exact h

private theorem realPair_den (e : Fin 2) (z : ℂ) :
    realPair e z = D (z + (e.val : ℂ)) * D (-z + (e.val : ℂ)) /
      (D (1 + (z + (e.val : ℂ))) * D (1 + (-z + (e.val : ℂ)))) := by
  unfold realPair realStep
  rw [div_mul_div_comm, add_comm _ 1, add_comm (-z + _) 1]
  change _ = ((Gammaℝ _)⁻¹ * (Gammaℝ _)⁻¹) / ((Gammaℝ _)⁻¹ * (Gammaℝ _)⁻¹)
  rw [← mul_inv, ← mul_inv, inv_div_inv]

theorem realPair_even (z : ℂ) :
    realPair 0 z = (-z / (2 * π)) * (sin (π * z / 2) / cos (π * z / 2)) := by
  rw [realPair_den]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero]
  rw [← sub_eq_add_neg, cos_reflection, gammaReal_denominator_recurrence (-z),
    show -z + 2 = 2 - z by ring, ← sin_reflection]
  ring

theorem realPair_odd {z : ℂ} (hz : z ≠ 0) :
    realPair 1 z = (z / (2 * π)) * (cos (π * z / 2) / sin (π * z / 2)) := by
  have hs : D (z + 2) * D (2 - z) = sin (π * z / 2) / (z / (2 * π)) := by
    have hp : (2 : ℂ) * π ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [eq_div_iff (div_ne_zero hz hp),
      ← sin_reflection, gammaReal_denominator_recurrence z]
    ring
  rw [realPair_den]
  simp only [Fin.val_one, Nat.cast_one]
  rw [show 1 + (z + 1) = z + 2 by ring, show 1 + (-z + 1) = 2 - z by ring, hs,
    add_comm z 1, show -z + 1 = 1 - z by ring, cos_reflection, div_div_eq_mul_div]
  ring

theorem realPair_odd_zero : realPair 1 0 = (1 / (π : ℂ)) ^ 2 := by
  have h := Gammaℝ_mul_Gammaℝ_add_one 1
  rw [Gammaℝ_one, one_mul, Gammaℂ_one] at h
  simp [realPair, realStep, Gammaℝ_one, h, sq]

theorem realPair_even_imaginary (t : ℝ) :
    realPair 0 (t * I) =
      ((t / (2 * π) * (Real.sinh (π * t / 2) / Real.cosh (π * t / 2)) : ℝ) : ℂ) := by
  rw [realPair_even, show (π : ℂ) * (t * I) / 2 = (π * t / 2) * I by ring,
    sin_mul_I, cos_mul_I]
  push_cast
  linear_combination -(t / (2 * (π : ℂ))) * (sinh (π * t / 2) / cosh (π * t / 2)) * I_sq

theorem realPair_odd_imaginary {t : ℝ} (ht : t ≠ 0) :
    realPair 1 (t * I) =
      ((t / (2 * π) * (Real.cosh (π * t / 2) / Real.sinh (π * t / 2)) : ℝ) : ℂ) := by
  rw [realPair_odd (mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero),
    show (π : ℂ) * (t * I) / 2 = (π * t / 2) * I by ring, sin_mul_I, cos_mul_I]
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_I]
  ring_nf
  rw [I_sq]
  ring

theorem inducedPair_imaginary (k : ℕ) (t : ℝ) :
    inducedPair k (t * I) = ((((k : ℝ) / 2) ^ 2 + t ^ 2) / (2 * π) ^ 2 : ℝ) := by
  unfold inducedPair
  push_cast
  linear_combination -((t : ℂ) ^ 2 / (2 * (π : ℂ)) ^ 2) * I_sq

end Reflection

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
