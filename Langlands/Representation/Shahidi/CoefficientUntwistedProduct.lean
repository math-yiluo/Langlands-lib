import Langlands.Representation.Shahidi.CoarseCoefficientMultiplication
import Langlands.Representation.Shahidi.LeviCoefficientConstituent
import Langlands.Representation.Whittaker.Transport

/-! # Local coefficients for an untwisted normalized product -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

variable {F}

set_option maxHeartbeats 1500000 in
/-- Rectangular local coefficients of generic pairs respect equivalences of
the two inducing representations. -/
theorem IsLeviRectangularLocalCoefficient.congr_equiv
    {m n : ℕ} {V₁ V₂ W₁ W₂ : Type uV}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
    {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
    {ρ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W₁}
    {ρ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W₂}
    {ψ : UnitaryAdditiveCharacter F.Carrier} {νI νJ : AdditiveHaarMeasure F.Carrier}
    {C : RatFunc ℂ}
    (hC : IsLeviRectangularLocalCoefficient F ψ νI νJ π₁ π₂ C)
    (hψ : (T).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ m π₁) (h₂ : IsGeneric ψ n π₂) (e₁ : π₁.Equiv ρ₁) (e₂ : π₂.Equiv ρ₂) :
    IsLeviRectangularLocalCoefficient F ψ νI νJ ρ₁ ρ₂ C := by
  have hρ₁ := (isGeneric_iff_of_equiv ψ m e₁).1 h₁
  have hρ₂ := (isGeneric_iff_of_equiv ψ n e₂).1 h₂
  obtain ⟨_, hC'⟩ := PadicField.TopologicalData.leviShahidiLocalCoefficientExistence.{uF, uV}
    T m n ψ hψ νI νJ νJ W₁ W₂ ρ₁ ρ₂ hρ₁ hρ₂
  exact (T).isLeviShahidiLocalCoefficient_of_embed e₁.symm.toIntertwiningMap
    e₂.symm.toIntertwiningMap e₁.symm.toLinearEquiv.injective e₂.symm.toLinearEquiv.injective
    h₁.2.1.1 h₂.2.1.1 hC hC'

variable (F)

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport

private theorem factorTwist_zero_representation {d : ℕ}
    (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier)) :
    (factorTwist F T A 0).representation = A.representation := by
  change twist ((T).determinantComplexPower d 0) A.representation = A.representation
  rw [PadicField.TopologicalData.determinantComplexPower_zero, twist_one]

variable {b c : ℕ}
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (C : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (c + 1) F.Carrier))

local notation "B₀" => factorTwist F T B 0
local notation "C₀" => factorTwist F T C 0
local notation "BC₀" => twoBlockProductSmoothRep F (m := b) (n := c) B₀ C₀
local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) B C

/-- The product of the two zero determinant twists is equivalent to the
product with the original inducing actions. -/
def zeroTwistedTwoBlockProductEquiv : (BC₀).representation.Equiv (BC).representation := by
  let π₀ := pairFamily (B₀).representation (C₀).representation
  let π := pairFamily B.representation C.representation
  have e (i : Fin 2) : (π₀ i).Equiv (π i) := by
    refine Fin.cases (motive := fun j => (π₀ j).Equiv (π j)) ?_ ?_ i
    · exact equivOfRepresentationEq (factorTwist_zero_representation F B)
    · intro j
      refine Fin.cases (motive := fun k => (π₀ k.succ).Equiv (π k.succ)) ?_ finZeroElim j
      exact equivOfRepresentationEq (factorTwist_zero_representation F C)
  exact (T).normalizedProductInducedEquiv (twoBlockShape b c) e

private theorem rationalRescale_one_apply (R : RatFunc ℂ) : rationalRescale 1 R = R := by
  rw [rationalRescale_num_div_denom]
  simp [RatFunc.num_div_denom]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
/-- The local coefficient of the exchange with an irreducible generic
normalized product is the product of the two pair coefficients. -/
theorem firstPastPairCoefficient_multiplication_zero
    {a : ℕ} (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
    (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (νJ : AdditiveHaarMeasure F.Carrier) (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ a A.representation) (hB : IsGeneric ψ b B.representation)
    (hC : IsGeneric ψ c C.representation)
    (hBC : IsGeneric ψ (b + 1 + c)
      (twoBlockProductSmoothRep F (m := b) (n := c) B C).representation)
    {CAB CAC CABC : RatFunc ℂ}
    (hCAB : IsLeviRectangularLocalCoefficient F ψ ν.val νJ A.representation B.representation CAB)
    (hCAC : IsLeviRectangularLocalCoefficient F ψ ν.val νJ A.representation C.representation CAC)
    (hCABC : IsLeviRectangularLocalCoefficient F ψ ν.val νJ A.representation
      (twoBlockProductSmoothRep F (m := b) (n := c) B C).representation CABC) :
    CABC = CAB * CAC := by
  let e := zeroTwistedTwoBlockProductEquiv F B C
  have hBC₀ := (isGeneric_iff_of_equiv ψ (b + 1 + c) e).2 hBC
  have hCABC₀ := hCABC.congr_equiv hψ hA hBC (Representation.Equiv.refl _) e.symm
  have he := firstPastPairCoefficient_multiplication.{uF, uV} F A B C 0 0
    ψ ν νJ hψ hA hB hC hBC₀ hCAB hCAC hCABC₀
  have hunit : spectralShiftUnit (T).residueCardinality (T).residueCardinality_gt_one 0 = 1 := by
    apply Units.ext
    simp [spectralPoint]
  simpa only [Complex.ofReal_zero, neg_zero, hunit, rationalRescale_one_apply] using he

end Langlands.Shahidi
