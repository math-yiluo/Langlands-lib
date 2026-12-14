import Langlands.Representation.Shahidi.WhittakerTypeCoarseScalar
import Langlands.Representation.RankinSelberg.HighlyRamified.UniverseTransport

/-! # Multiplication of local coefficients for an embedded generic representation -/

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


open private comp_mem_functionals from Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof
open private scalarCharacter_twoBlockFactors from Langlands.Representation.Shahidi.CoarseCoefficientMultiplication
open private rationalRescale_one_apply from Langlands.Representation.Shahidi.CoefficientUntwistedProduct

set_option hygiene false in
local notation "Rep[" i "]" => SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (i + 1) F.Carrier)

section Embed
variable {m n : ℕ} (A : Rep[m]) (B S : Rep[n]) (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- A nonzero Whittaker form on an ambient representation of Whittaker type
restricts nontrivially to each generic subrepresentation. -/
theorem whittaker_restrict_ne_zero (hB : IsOfWhittakerType n (standardCharacter ψ n) B.representation)
    (hS : IsGeneric ψ n S.representation) (i : S.representation.IntertwiningMap B.representation)
    (hi : Function.Injective i) (ℓ : glFunctionals ψ n B.representation) (hℓ : ℓ.val ≠ 0) :
    ℓ.val.comp i.toLinearMap ≠ 0 := by
  obtain ⟨k, hk⟩ := hS.2.2
  obtain ⟨L, hL⟩ := (T).exists_glFunctional_extension n i hi B.isSmooth ψ k
  obtain ⟨c, rfl⟩ := hB.eq_smul (ℓ₀ := ℓ) hℓ L
  intro h
  apply hk
  rw [← hL]
  change (c • ℓ.val).comp i.toLinearMap = 0
  rw [LinearMap.smul_comp, h, smul_zero]

set_option maxHeartbeats 1500000 in
/-- Lift the coefficient to the ambient representation using a nonzero test
from the subrepresentation for each choice of inducing functionals. -/
theorem leviRectangularLocalCoefficient_of_embedded (ν νJ : AdditiveHaarMeasure F.Carrier)
    (hA : IsGeneric ψ m A.representation)
    (hB : IsOfWhittakerType n (standardCharacter ψ n) B.representation)
    (hS : IsGeneric ψ n S.representation) (i : S.representation.IntertwiningMap B.representation)
    (hi : Function.Injective i)
    {ωA ωB : F.Carrierˣ →* ℂˣ}
    (hωA : Classification.HasGLCentralCharacter F.Carrier (m + 1) A.representation ωA)
    (hωB : Classification.HasGLCentralCharacter F.Carrier (n + 1) B.representation ωB)
    (hpres : HasExchangePresentation F (twoBlockShape m n)
      (Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) A B) (Equiv.swap (0 : Fin 2) 1) ν)
    {C : RatFunc ℂ} (hC : IsLeviRectangularLocalCoefficient F ψ ν νJ A.representation S.representation C) :
    IsLeviRectangularLocalCoefficient F ψ ν νJ A.representation B.representation C := by
  constructor
  · obtain ⟨l, hl⟩ := hA.2.2
    obtain ⟨k, hk⟩ := hS.2.2
    obtain ⟨L, hL⟩ := (T).exists_glFunctional_extension n i hi B.isSmooth ψ k
    refine ⟨_, l.property, _, L.property, hl, fun h => hk ?_⟩
    rw [← hL, h, LinearMap.zero_comp]
  intro l hl k hk h₁ h₂
  have hn := whittaker_restrict_ne_zero.{uF,uV} F B S ψ hB hS i hi ⟨k,hk⟩ h₂
  have hc := hC.2 l hl _ (comp_mem_functionals (N := upperUnipotent (n+1) F.Carrier)
    (θ := standardCharacter ψ n) ⟨k,hk⟩ i) h₁ hn
  exact leviCoefficientFor_of_singleTest.{uF,uV} F A B ψ ν νJ (isOfWhittakerType_of_isGeneric F hA)
    hB ⟨l,hl⟩ ⟨k,hk⟩ h₁ h₂ ![ωA,ωB] (scalarCharacter_twoBlockFactors F A B hωA hωB) hpres
    (hasLeviCoefficientTest_of_map.{uF,uV} F A B ψ ν νJ l k C S i hc)

end Embed

/-- Realization of a representation as a subrepresentation of the literal
normalized product of the specified two blocks. -/
def EmbedsInTwoBlockProduct {b c : ℕ} (B : Rep[b]) (C : Rep[c]) (S : Rep[b+1+c]) : Prop :=
  ∃ i : S.representation.IntertwiningMap (twoBlockProductSmoothRep F B C).representation,
    Function.Injective i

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


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
private theorem multiplication_embedded_twists (S : Rep[b+1+c])
    (i : S.representation.IntertwiningMap (BC).representation) (hi : Function.Injective i)
    (ωBC : F.Carrierˣ →* ℂˣ)
    (hωBC : Classification.HasGLCentralCharacter F.Carrier (b+1+c+1) (BC).representation ωBC)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (νJ : AdditiveHaarMeasure F.Carrier) (hψ : (T).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ a σ₁.representation) (h₂ : IsGeneric ψ b σ₂.representation)
    (h₃ : IsGeneric ψ c σ₃.representation) (hS : IsGeneric ψ (b + 1 + c) S.representation)
    {CAB CAC CABC : RatFunc ℂ}
    (hCAB : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation σ₂.representation CAB)
    (hCAC : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation σ₃.representation CAC)
    (hCS : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation S.representation
      CABC) :
    CABC = rationalRescale (spectralShiftUnit q hq (-(r₂ : ℂ))) CAB *
      rationalRescale (spectralShiftUnit q hq (-(r₃ : ℂ))) CAC := by
  obtain ⟨ℓ₁, hℓ₁⟩ := h₁.2.2
  obtain ⟨ℓ₂, hℓ₂⟩ := h₂.2.2
  obtain ⟨ℓ₃, hℓ₃⟩ := h₃.2.2
  obtain ⟨ω₁, hω₁⟩ := exists_scalar_block_character σ₁ h₁.1 h₁.2.1
  obtain ⟨ω₂, hω₂⟩ := exists_scalar_block_character σ₂ h₂.1 h₂.2.1
  obtain ⟨ω₃, hω₃⟩ := exists_scalar_block_character σ₃ h₃.1 h₃.2.1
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
  have hBC := twoBlockInduced_isOfWhittakerType F ψ ht₂ ht₃
  have hp := firstPastPairPresentation.{uF,uV} F σ₁ σ₂ σ₃ r₂ r₃ ψ ν
    ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ ⟨h₃.1, h₃.2.1⟩
  have hCABC := leviRectangularLocalCoefficient_of_embedded.{uF,uV} F σ₁ BC S ψ ν.val νJ
    h₁ hBC hS i hi hω₁ hωBC hp hCS
  have hIntegral := firstPastPairIntegralComparison_on_right_induced.{uF,uV} F σ₁ σ₂ σ₃ r₂ r₃
    ψ ν ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ ⟨h₃.1, h₃.2.1⟩
  apply firstPastPairCoefficient_eq_product F (ω := ω₁)
  exact firstPastPairCoefficientScalarIdentity_of_whittakerType.{uF, uV} F
    σ₁ σ₂ σ₃ r₂ r₃ ψ ν.val νJ hψ h₁ h₂ h₃ hBC hp
    ℓ₁ ℓ₂ ℓ₃ J.val hℓ₁ hℓ₂ hℓ₃ J.property.1 J.property.2 ω₁ ω₂ ω₃ ωBC
    (scalarCharacter_twoBlockFactors F σ₁ σ₂ hω₁ hω₂)
    (scalarCharacter_twoBlockFactors F σ₁ σ₃ hω₁ hω₃)
    (scalarCharacter_twoBlockFactors F σ₁ BC hω₁ hωBC)
    CAB CAC CABC
    (hCAB.2 ℓ₁.val ℓ₁.property ℓ₂.val ℓ₂.property hℓ₁ hℓ₂)
    (hCAC.2 ℓ₁.val ℓ₁.property ℓ₃.val ℓ₃.property hℓ₁ hℓ₃)
    (hCABC.2 ℓ₁.val ℓ₁.property J.val.val J.val.property hℓ₁ J.property.1) hIntegral


set_option maxHeartbeats 2600000 in
/-- The coefficient against a generic subrepresentation of an induced pair
is the product of the coefficients against the two generic inducing blocks. -/
theorem firstPastPairCoefficient_multiplication_embedded
    (S : Rep[b+1+c]) (hemb : EmbedsInTwoBlockProduct F σ₂ σ₃ S)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (νJ : AdditiveHaarMeasure F.Carrier) (hψ : (T).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ a σ₁.representation) (h₂ : IsGeneric ψ b σ₂.representation)
    (h₃ : IsGeneric ψ c σ₃.representation) (hS : IsGeneric ψ (b + 1 + c) S.representation)
    {CAB CAC CABC : RatFunc ℂ}
    (hCAB : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation σ₂.representation CAB)
    (hCAC : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation σ₃.representation CAC)
    (hCS : IsLeviRectangularLocalCoefficient F ψ ν.val νJ σ₁.representation S.representation CABC) :
    CABC = CAB * CAC := by
  obtain ⟨i, hi⟩ := hemb
  obtain ⟨ω₂, hω₂⟩ := exists_scalar_block_character σ₂ h₂.1 h₂.2.1
  obtain ⟨ω₃, hω₃⟩ := exists_scalar_block_character σ₃ h₃.1 h₃.2.1
  let e := (zeroTwistedTwoBlockProductEquiv F σ₂ σ₃).symm
  have hω := HighlyRamified.hasScalarCharacter_of_equiv e
    (hasGLCentralCharacter_twoBlockProduct.{uF,uV} F σ₂ σ₃ hω₂ hω₃)
  have he := multiplication_embedded_twists.{uF,uV} F σ₁ σ₂ σ₃ 0 0 S
    (e.toIntertwiningMap.comp i) (e.injective.comp hi) _ hω ψ ν νJ hψ h₁ h₂ h₃ hS hCAB hCAC hCS
  have hunit : spectralShiftUnit q hq 0 = 1 := by
    apply Units.ext
    simp [spectralPoint]
  simpa only [Complex.ofReal_zero, neg_zero, hunit, rationalRescale_one_apply] using he

end Langlands.Shahidi
