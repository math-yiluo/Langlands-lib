import Langlands.Representation.Shahidi.CoarseSliceConvergence
import Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof

/-! # Multiplication of local coefficients for an irreducible induced pair -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

/-- Local coefficients for rectangular products of the scalar intertwining
and Jacquet measures, with the same scalar measure for the two Jacquet graphs. -/
abbrev IsLeviRectangularLocalCoefficient {m n : ℕ} {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (νI νJ : AdditiveHaarMeasure F.Carrier)
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W) (C : RatFunc ℂ) : Prop :=
  (T).IsLeviShahidiLocalCoefficient π ρ ψ (rectangularMeasure νI (n + 1) (m + 1))
    (rectangularMeasure νJ (n + 1) (m + 1)) (rectangularMeasure νJ (m + 1) (n + 1)) C

private theorem scalarCharacter_twoBlockFactors {m n : ℕ}
    (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))
    {ωA ωB : F.Carrierˣ →* ℂˣ}
    (hωA : Classification.HasScalarCharacter A.representation GeneralLinear.scalar ωA)
    (hωB : Classification.HasScalarCharacter B.representation GeneralLinear.scalar ωB) :
    ∀ i, Classification.HasScalarCharacter
      (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B i).representation
      GeneralLinear.scalar (![ωA, ωB] i) := by
  intro i
  fin_cases i
  · exact hωA
  · exact hωB

open private factorTwist from Langlands.Representation.Shahidi.LeviJacquetFlatSwapTransport
open private complexPowerTwist_isOfWhittakerType
  from Langlands.Representation.Shahidi.LeviJacquetHalfPlaneComposition
open private exists_scalar_block_character
  from Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof

variable {a b c : ℕ}
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (r₂ r₃ : ℝ)

local notation "τ₂" => factorTwist F T (d := b + 1) σ₂ (r₂ : ℂ)
local notation "τ₃" => factorTwist F T (d := c + 1) σ₃ (r₃ : ℂ)
local notation "BC" => twoBlockProductSmoothRep F (m := b) (n := c) τ₂ τ₃
local notation "q" => F.canonicalTopologicalData.residueCardinality
local notation "hq" => F.canonicalTopologicalData.residueCardinality_gt_one

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3000 in
/-- The exchange with an irreducible generic product of two real twists
has local coefficient equal to the product of the shifted pair coefficients. -/
theorem firstPastPairCoefficient_multiplication
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (νJ : AdditiveHaarMeasure F.Carrier) (hψ : (T).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ a σ₁.representation) (h₂ : IsGeneric ψ b σ₂.representation)
    (h₃ : IsGeneric ψ c σ₃.representation) (hBC : IsGeneric ψ (b + 1 + c) (BC).representation)
    {CAB CAC CABC : RatFunc ℂ}
    (hCAB : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation σ₂.representation CAB)
    (hCAC : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation σ₃.representation CAC)
    (hCABC : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation (BC).representation
      CABC) :
    CABC = rationalRescale (spectralShiftUnit q hq (-(r₂ : ℂ))) CAB *
      rationalRescale (spectralShiftUnit q hq (-(r₃ : ℂ))) CAC := by
  obtain ⟨ℓ₁, hℓ₁⟩ := h₁.2.2
  obtain ⟨ℓ₂, hℓ₂⟩ := h₂.2.2
  obtain ⟨ℓ₃, hℓ₃⟩ := h₃.2.2
  obtain ⟨ω₁, hω₁⟩ := exists_scalar_block_character σ₁ h₁.1 h₁.2.1
  obtain ⟨ω₂, hω₂⟩ := exists_scalar_block_character σ₂ h₂.1 h₂.2.1
  obtain ⟨ω₃, hω₃⟩ := exists_scalar_block_character σ₃ h₃.1 h₃.2.1
  obtain ⟨ωBC, hωBC⟩ := exists_scalar_block_character BC hBC.1 hBC.2.1
  let e₂ : glFunctionals ψ b (τ₂).representation :=
    ⟨ℓ₂.val, (complexPowerTwistFunctionalEquiv F ψ σ₂.representation r₂ ℓ₂).property⟩
  let e₃ : glFunctionals ψ c (τ₃).representation :=
    ⟨ℓ₃.val, (complexPowerTwistFunctionalEquiv F ψ σ₃.representation r₃ ℓ₃).property⟩
  have ht₂ := complexPowerTwist_isOfWhittakerType F ψ σ₂.representation r₂
    (isOfWhittakerType_of_isGeneric F h₂)
  have ht₃ := complexPowerTwist_isOfWhittakerType F ψ σ₃.representation r₃
    (isOfWhittakerType_of_isGeneric F h₃)
  let J := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F
    (τ₂).representation (τ₃).representation ψ νJ ht₂ ht₃ e₂ e₃ hℓ₂ hℓ₃
  have hIntegral := firstPastPairIntegralComparison_on_right.{uF, uV} F σ₁ σ₂ σ₃ r₂ r₃
    ψ ν ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ ⟨h₃.1, h₃.2.1⟩ ⟨hBC.1, hBC.2.1⟩
  apply firstPastPairCoefficient_eq_product F (ω := ω₁)
  exact firstPastPairCoefficientScalarIdentity_of_integralComparison.{uF, uV} F
    σ₁ σ₂ σ₃ r₂ r₃ ψ ν.val νJ hψ h₁ h₂ h₃ hBC
    ℓ₁ ℓ₂ ℓ₃ J.val hℓ₁ hℓ₂ hℓ₃ J.property.1 J.property.2 ω₁ ω₂ ω₃ ωBC
    (scalarCharacter_twoBlockFactors F σ₁ σ₂ hω₁ hω₂)
    (scalarCharacter_twoBlockFactors F σ₁ σ₃ hω₁ hω₃)
    (scalarCharacter_twoBlockFactors F σ₁ BC hω₁ hωBC)
    CAB CAC CABC
    (hCAB.2 ℓ₁.val ℓ₁.property ℓ₂.val ℓ₂.property hℓ₁ hℓ₂)
    (hCAC.2 ℓ₁.val ℓ₁.property ℓ₃.val ℓ₃.property hℓ₁ hℓ₃)
    (hCABC.2 ℓ₁.val ℓ₁.property J.val.val J.val.property hℓ₁ J.property.1) hIntegral

end Langlands.Shahidi
