import Langlands.Representation.Shahidi.EqualRankUnitaryUniform
import Langlands.Representation.Shahidi.LeviCoefficientSecondTwist
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof
import Langlands.Representation.Classification.SupercuspidalTwist
import Langlands.Representation.RankinSelberg.AdjacentRankFixedGamma
import Langlands.Representation.RankinSelberg.UnramifiedTwistGammaProof
import Langlands.Representation.Unitary.SupercuspidalRealUnitarizationProof

/-! # The uniform equal-rank comparison for a supercuspidal second block -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis LocalFactor.PadicAbelian MeasureTheory RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d

/-- The signed comparison is transported by an unramified second-block twist
with the same measures. Its central character enters through its value at `-1`. -/
theorem leviLocalCoefficientGammaComparison_twistSecond
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : SelfDualHaar T ψ)
    {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂]
    (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
    (ω ω' : F.Carrierˣ →* ℂˣ) (hω : ω' (-1) = ω (-1))
    (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) (u : ℂ)
    (h : IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω μ μJ μJ') :
    IsLeviLocalCoefficientGammaComparison F ψ ν π₁
      (twist ((T).determinantComplexPower (n + 1) u) π₂) ω' μ μJ μJ' := by
  obtain ⟨C, G, hC, hG, hCG⟩ := h
  let c := spectralShiftUnit (T).residueCardinality (T).residueCardinality_gt_one (-u)
  let χ := (T).determinantComplexPower (n + 1) u
  have hC' := leviShahidiLocalCoefficient_twistSecond F π₁ π₂ ψ μ μJ μJ' u C hC
  have hG' := RankinSelberg.Padic.symmetricGammaFactor_determinantComplexPower_of_transport F
    unramifiedTwistGamma.{uF, uV, uV} ψ ν π₁ (smoothContragredient π₂) (-u) G hG
  rw [(T).determinantComplexPower_neg] at hG'
  let e := smoothContragredientTwistEquiv χ π₂ ((T).isOpen_ker_determinantComplexPower (n + 1) u)
  refine ⟨rationalRescale c C, rationalRescale c G, hC',
    (IsPadicSymmetricGammaFactor.congr_equiv (Representation.Equiv.refl π₁) e).mpr hG', ?_⟩
  rw [hCG, hω, RatFunc.smul_eq_C_mul, RatFunc.smul_eq_C_mul, map_mul, rationalRescale_C]

private theorem determinantComplexPower_scalar_neg_one (d : ℕ) (u : ℂ) :
    (T).determinantComplexPower d u (GeneralLinear.scalar (-1)) = 1 := by
  have hord : (T).ord (-1 : F.Carrier) = 0 := by
    have h := (T).ord_mul (x := (-1 : F.Carrier)) (y := (-1 : F.Carrier)) (by simp) (by simp)
    rw [neg_mul_neg, one_mul, (T).ord_one] at h
    omega
  have hAbs : (T).normalizedAbsUnits (-1) = 1 := by
    apply Units.ext
    apply NNReal.eq
    rw [(T).normalizedAbsUnits_coe]
    change (T).normalizedAbs (-1 : F.Carrier) = 1
    rw [(T).normalizedAbs_of_ne_zero (by simp), hord, neg_zero, zpow_zero]
  apply Units.ext
  rw [(T).determinantComplexPower_apply, (T).determinantNorm_scalar, hAbs]
  simp

variable (n : ℕ)

local notation "d" => n + 1 + 1
local notation "GL" => GeneralLinear (n + 1 + 1) F.Carrier

/-- In equal ranks at least two the rational comparison holds for a generic
first block and a supercuspidal second block, with measures chosen before both. -/
def LeviUniformSupercuspidalEqualRank (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : SelfDualHaar T ψ) : Prop :=
  ∃ νI : AdditiveHaarMeasure F.Carrier,
    ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (π₁ : Representation ℂ GL V₁) (π₂ : Representation ℂ GL V₂),
      IsGeneric ψ (n + 1) π₁ → IsGeneric ψ (n + 1) π₂ → GeneralLinear.IsSupercuspidal π₂ →
      ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier d π₂ ω →
        IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
          (rectangularMeasure νI d d) (rectangularMeasure ν.val d d) (rectangularMeasure ν.val d d)

set_option maxHeartbeats 5000000 in
/-- Unitarize the supercuspidal block and shift both rational functions back
to the original parameter, keeping the uniform measures. -/
theorem leviUniformSupercuspidalEqualRank (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : SelfDualHaar T ψ) (hψ : (T).additiveConductor ψ = 0) :
    LeviUniformSupercuspidalEqualRank.{uF, uV} F n ψ ν := by
  obtain ⟨νI, hI⟩ := leviUniformUnitarySupercuspidalEqualRank.{uF, uV} F n ψ ν hψ
  refine ⟨νI, ?_⟩
  intro V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ hsc ω hω
  obtain ⟨t, ht⟩ := supercuspidalRealUnitarization.{uF, uV} p F T d (Nat.succ_pos (n + 1))
    V₂ π₂ h₂.1 hsc
  let u := (t : ℂ)
  let χ := (T).determinantComplexPower d u
  let τ := twist χ π₂
  let ωτ := ω * χ.comp GeneralLinear.scalar
  have hωτ : Classification.HasGLCentralCharacter F.Carrier d τ ωτ :=
    Classification.hasScalarCharacter_twist χ hω
  have hsign : ω (-1) = ωτ (-1) := by
    change ω (-1) = ω (-1) * χ (GeneralLinear.scalar (-1))
    rw [determinantComplexPower_scalar_neg_one F, mul_one]
  let z := LocalFactor.spectralParameter (T).residueCardinality (T).residueCardinality_real_pos u
  let χ₀ : Quasicharacter F.Carrier := ⟨(T).unramifiedCharacter z, (T).continuous_unramifiedCharacter z⟩
  have hτ : IsGeneric ψ (n + 1) τ := UniformRankOneTwist.isGeneric_twist F ψ π₂ h₂ χ₀
  have hτunit : IsUnitarizable τ := by
    simpa only [τ, χ, u, (T).determinantComplexPower_ofReal, realPowerTwist] using ht
  have hτsc : GeneralLinear.IsSupercuspidal τ :=
    (GeneralLinear.isSupercuspidal_twist_iff χ ((T).isOpen_ker_determinantComplexPower d u)
      (GeneralLinear.ker_determinant_le_ker_comp ((T).unramifiedCharacter z)) π₂).mpr hsc
  have h := hI π₁ τ h₁ hτ hτunit hτsc ωτ hωτ
  have h' := leviLocalCoefficientGammaComparison_twistSecond F ψ ν π₁ τ ωτ ω hsign _ _ _ (-u) h
  rw [(T).determinantComplexPower_neg] at h'
  change IsLeviLocalCoefficientGammaComparison F ψ ν π₁ (twist χ⁻¹ (twist χ π₂)) ω _ _ _ at h'
  rwa [twist_inv_twist] at h'

end Langlands.Shahidi
