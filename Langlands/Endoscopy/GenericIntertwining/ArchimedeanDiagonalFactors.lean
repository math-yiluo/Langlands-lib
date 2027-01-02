import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryProduct

/-! # Arthur's modified gamma factors of full diagonal characters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors
  SmoothModel.PhaseCoordinate
open scoped NNReal


/-- The modified gamma factor of an individual real character. -/
def realModifiedGamma (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (d : RealCharacterData) (s : ℂ) : ℂ :=
  (d.epsilon a c hc s : ℂ) * d.lFactor.denominator s / d.lFactor.denominator (1 + s)

/-- The modified gamma factor of an individual complex character. -/
def complexModifiedGamma (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) (d : ComplexCharacterData) (s : ℂ) : ℂ :=
  (d.epsilon a c hc s : ℂ) * d.lFactor.denominator s / d.lFactor.denominator (1 + s)

theorem realModifiedGamma_shift (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) {d e : RealCharacterData}
    (he : e.exponent = 0) (hp : d.parity = e.parity) (s : ℂ) :
    realModifiedGamma a c hc d s = realModifiedGamma a c hc e (s + d.exponent) := by
  have hl (z : ℂ) : d.lFactor.denominator z = e.lFactor.denominator (z + d.exponent) := by
    apply congrArg gammaReal.denominator
    rw [hp,he]
    ring
  have hε : (d.epsilon a c hc s : ℂ) = (e.epsilon a c hc (s + d.exponent) : ℂ) := by
    have ha : ((|(a : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)
    rw [RealCharacterData.coe_epsilon,RealCharacterData.coe_epsilon,d.character_eq,e.character_eq,
      hp,he,Complex.cpow_zero,show s + d.exponent - 1 = d.exponent + (s - 1) by ring,
      Complex.cpow_add _ _ ha]
    ring
  rw [realModifiedGamma,realModifiedGamma,hε,hl,hl (1+s),add_assoc]

theorem complexModifiedGamma_shift (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) {d e : ComplexCharacterData}
    (he : e.exponent = 0) (hp : d.weight = e.weight) (s : ℂ) :
    complexModifiedGamma a c hc d s = complexModifiedGamma a c hc e (s + d.exponent) := by
  have hl (z : ℂ) : d.lFactor.denominator z = e.lFactor.denominator (z + d.exponent) := by
    apply congrArg gammaComplex.denominator
    rw [hp,he]
    ring
  have hε : (d.epsilon a c hc s : ℂ) = (e.epsilon a c hc (s + d.exponent) : ℂ) := by
    have ha : (‖(a : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)
    rw [ComplexCharacterData.coe_epsilon,ComplexCharacterData.coe_epsilon,d.character_eq,e.character_eq,
      hp,he,mul_zero,Complex.cpow_zero,
      show 2 * (s + d.exponent - 1) = 2 * d.exponent + 2 * (s - 1) by ring,
      Complex.cpow_add _ _ ha]
    ring
  rw [complexModifiedGamma,complexModifiedGamma,hε,hl,hl (1+s),add_assoc]

theorem realEntryBlock_pinned_eq (a : ℝˣ) (d : RealCharacterData) (hd : d.exponent = 0) (s : ℂ) :
    (realEntryBlock a d hd).pinned s = realModifiedGamma a (groundScale a) (groundScale_pos a) d s := by
  rw [realEntryBlock,WallSpectrum.pinned_single,GradedFactor.inverseArthur,inv_div]
  change (realEpsilon [.character d] a (groundScale a) (groundScale_pos a) s : ℂ) *
    (realLFactor [.character d]).denominator s / (realLFactor [.character d]).denominator (1+s) = _
  rw [realEpsilon_singleton,realLFactor_singleton]
  rfl

theorem complexEntryBlock_pinned_eq (a : ℝˣ) (d : ComplexCharacterData) (hd : d.exponent = 0) (s : ℂ) :
    (complexEntryBlock a d hd).pinned s =
      complexModifiedGamma (realToComplex a) (groundScale a ^ 2) (pow_pos (groundScale_pos a) _) d s := by
  rw [complexEntryBlock,WallSpectrum.pinned_single,GradedFactor.inverseArthur,inv_div]
  change (complexEpsilon [d] (realToComplex a) (groundScale a ^ 2) (pow_pos (groundScale_pos a) _) s : ℂ) *
    (complexLFactor [d]).denominator s / (complexLFactor [d]).denominator (1+s) = _
  rw [complexEpsilon_singleton,complexLFactor_singleton]
  rfl

variable {n : ℕ}

/-- The real quotient factor, with the radial shift read from the full characters. -/
theorem realQuotientBlock_shift (a : ℝˣ) (δ ε : Fin n → RealCharacterData)
    (he : ∀ i, (ε i).exponent = 0) (hp : ∀ i, (δ i).parity = (ε i).parity)
    (i j : Fin n) (s : ℂ) :
    realModifiedGamma a (groundScale a) (groundScale_pos a) ((δ i).mul (δ j).inverse) s =
      (realQuotientBlock a ε he i j).pinned (s + ((δ i).exponent - (δ j).exponent)) := by
  rw [realQuotientBlock,realEntryBlock_pinned_eq]
  have hz : ((ε i).mul (ε j).inverse).exponent = 0 := by
    change (ε i).exponent + -(ε j).exponent = 0
    rw [he,he,neg_zero,add_zero]
  have h : ((δ i).mul (δ j).inverse).parity = ((ε i).mul (ε j).inverse).parity :=
    congrArg₂ (· + ·) (hp i) (hp j)
  exact realModifiedGamma_shift _ _ _ hz h s

/-- The complex quotient factor, with the radial shift read from the full characters. -/
theorem complexQuotientBlock_shift (a : ℝˣ) (δ ε : Fin n → ComplexCharacterData)
    (he : ∀ i, (ε i).exponent = 0) (hp : ∀ i, (δ i).weight = (ε i).weight)
    (i j : Fin n) (s : ℂ) :
    complexModifiedGamma (realToComplex a) (groundScale a ^ 2) (pow_pos (groundScale_pos a) _)
      ((δ i).mul (δ j).inverse) s =
      (complexQuotientBlock a ε he i j).pinned (s + ((δ i).exponent - (δ j).exponent)) := by
  rw [complexQuotientBlock,complexEntryBlock_pinned_eq]
  have hz : ((ε i).mul (ε j).inverse).exponent = 0 := by
    change (ε i).exponent + -(ε j).exponent = 0
    rw [he,he,neg_zero,add_zero]
  have h : ((δ i).mul (δ j).inverse).weight = ((ε i).mul (ε j).inverse).weight :=
    congrArg₂ (fun x y => x + -y) (hp i) (hp j)
  exact complexModifiedGamma_shift _ _ _ hz h s

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
