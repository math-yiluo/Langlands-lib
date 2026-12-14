import Langlands.Representation.Shahidi.LeviCoefficientReflection
import Langlands.Representation.Shahidi.ReflectedPairGamma
import Langlands.Representation.RankinSelberg.AdjacentRankLargeTwistGamma
import Langlands.Representation.RankinSelberg.HighlyRamified.UniverseTransport
import Langlands.Representation.Classification.SupercuspidalInverseTranspose

/-! # Reversal of the signed comparison with JPSS gamma factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open LocalFactor LocalFactor.PadicAbelian RankinSelberg.DominantRankTransport

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar F.canonicalTopologicalData ψ)
  (ω₁ ω₂ : F.Carrierˣ →* ℂˣ)

local notation "a" => (m + 1)
local notation "b" => (n + 1)
local notation "R₁" => reflectedBlock π₁
local notation "R₂" => reflectedBlock π₂

/-- The long Weyl operator identifies inverse transpose with block reflection. -/
def inverseTransposeReflectedEquiv : (inverseTransposePullback π₁).Equiv R₁ where
  toLinearEquiv := LinearMap.GeneralLinearGroup.toLinearEquiv (π₁.asGroupHom (weylLong a F.Carrier))
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    change π₁ (weylLong a F.Carrier) (π₁ (inverseTranspose a F.Carrier g) v) =
      π₁ (quotientReflection a F.Carrier g) (π₁ (weylLong a F.Carrier) v)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      quotientReflection_apply, mul_assoc _ (weylLong a F.Carrier), weylLong_mul_self, mul_one]

theorem isGeneric_reflectedBlock (hπ : IsGeneric ψ m π₁) :
    IsGeneric (ψ.scale (-1)) m R₁ :=
  (isGeneric_iff_of_equiv (ψ.scale (-1)) m (inverseTransposeReflectedEquiv F π₁)).mp
    (HighlyRamified.isGeneric_inverseTransposePullback F ψ π₁ hπ)

theorem isSupercuspidal_reflectedBlock (hπ : GeneralLinear.IsSupercuspidal π₁) :
    GeneralLinear.IsSupercuspidal R₁ :=
  GeneralLinear.isSupercuspidal_of_equiv (inverseTransposeReflectedEquiv F π₁)
    (GeneralLinear.isSupercuspidal_comp_inverseTranspose π₁ hπ)

theorem hasGLCentralCharacter_reflectedBlock
    (hω : Classification.HasGLCentralCharacter F.Carrier a π₁ ω₁) :
    Classification.HasGLCentralCharacter F.Carrier a R₁ ω₁⁻¹ :=
  HighlyRamified.hasScalarCharacter_of_equiv (inverseTransposeReflectedEquiv F π₁)
    (Classification.hasGLCentralCharacter_comp_inverseTranspose hω)

private theorem changeSign (m n : ℕ) (ω₁ ω₂ : F.Carrierˣ →* ℂˣ) :
    gammaCharacterChangeMonomial F m n ω₁ ω₂⁻¹ (-1) =
      RatFunc.C ((ω₁ (-1) : ℂ) ^ (n + 1) * (ω₂ (-1) : ℂ) ^ (m + 1)) := by
  have hord : (T).ord (-1 : F.Carrier) = 0 := by
    have h := (T).ord_mul (x := (-1 : F.Carrier)) (y := (-1 : F.Carrier)) (by simp) (by simp)
    rw [neg_mul_neg, one_mul, (T).ord_one] at h
    omega
  have ha : (T).normalizedAbs (-1 : F.Carrier) = 1 := by
    rw [(T).normalizedAbs_of_ne_zero (by simp), hord, neg_zero, zpow_zero]
  have he : ω₂⁻¹ (-1) = ω₂ (-1) := by
    change (ω₂ (-1))⁻¹ = _
    rw [← map_inv, inv_neg, inv_one]
  rw [gammaCharacterChangeMonomial, he, Units.val_neg, Units.val_one, hord, ha, mul_zero,
    zpow_zero, mul_one, Complex.ofReal_one, Complex.one_cpow, mul_one]
  rfl

private theorem sign_cancel (d : ℕ) (ω : F.Carrierˣ →* ℂˣ) :
    ((ω⁻¹ (-1) : ℂ) ^ d) * (ω (-1) : ℂ) ^ d = 1 := by
  rw [← mul_pow]
  change ((((ω (-1))⁻¹ : ℂˣ) : ℂ) * (ω (-1) : ℂ)) ^ d = 1
  simp

set_option maxHeartbeats 2500000 in
/-- Reversing the order and reflecting each block carries the JPSS comparison
back to the original pair with the original scalar measures. -/
theorem leviLocalCoefficientGammaComparison_of_reflection
    (hπ₁ : IsGeneric ψ m π₁) (hπ₂ : IsGeneric ψ n π₂)
    (hω₁ : Classification.HasGLCentralCharacter F.Carrier a π₁ ω₁)
    (hω₂ : Classification.HasGLCentralCharacter F.Carrier b π₂ ω₂)
    (νI νJ : AdditiveHaarMeasure F.Carrier)
    (h : IsLeviLocalCoefficientGammaComparison F (ψ.scale (-1)) (negatedSelfDualHaar F ψ μ)
      R₂ R₁ ω₁⁻¹ (rectangularMeasure νI a b) (rectangularMeasure νJ a b) (rectangularMeasure νJ b a)) :
    IsLeviLocalCoefficientGammaComparison F ψ μ π₁ π₂ ω₂
      (rectangularMeasure νI b a) (rectangularMeasure νJ b a) (rectangularMeasure νJ a b) := by
  obtain ⟨C, Gd, hC, hGd, hCG⟩ := h
  have hR₁ := isGeneric_reflectedBlock F π₁ ψ hπ₁
  let e := (inverseTransposeSmoothDualEquiv F R₁ hR₁.2.1 hR₁.1).symm.trans
    (inverseTransposeReflectedEquiv F R₁)
  have hd := (IsPadicSymmetricGammaFactor.congr_equiv (inverseTransposeReflectedEquiv F π₂).symm e).mp hGd
  rw [reflectedBlock_twice F, negatedSelfDualHaar_val] at hd
  have h₁ := ((T).isGeneric_iff_character π₁ ψ (ψ.scale (-1))).mp hπ₁
  have h₂ := HighlyRamified.isGeneric_inverseTransposePullback F ψ π₂ hπ₂
  have hσ := ((T).isGeneric_iff_character (inverseTransposePullback π₂) (ψ.scale (-1)) ψ).mp h₂
  have hd' := (Padic.isPadicSymmetricGammaFactor_comm F (ψ.scale (-1)) μ.val _ _
    (isOfWhittakerType_of_isGeneric F h₁) (isOfWhittakerType_of_isGeneric F h₂) Gd).mpr hd
  have hG := genericSymmetricGammaFactor_isPadic F ψ μ.val μ.property π₁ (inverseTransposePullback π₂) hπ₁ hσ
  have hchange := genericGamma_characterChange (F := F) ψ μ (-1) (negatedSelfDualHaar F ψ μ)
    π₁ (inverseTransposePullback π₂) ω₁ ω₂⁻¹ hπ₁ hσ hω₁
    (Classification.hasGLCentralCharacter_comp_inverseTranspose hω₂) hG hd'
  refine ⟨C, _, leviShahidiLocalCoefficient_of_reflection F π₁ π₂ ψ νI νJ C hC,
    (IsPadicSymmetricGammaFactor.congr_equiv (Representation.Equiv.refl π₁)
      (inverseTransposeSmoothDualEquiv F π₂ hπ₂.2.1 hπ₂.1)).mp hG, ?_⟩
  rw [hCG, hchange, changeSign, RatFunc.smul_eq_C_mul, RatFunc.smul_eq_C_mul,
    ← mul_assoc, ← map_mul, ← mul_assoc, sign_cancel, one_mul]

end Langlands.Shahidi
