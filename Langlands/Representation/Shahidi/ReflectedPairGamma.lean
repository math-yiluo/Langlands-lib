import Langlands.Representation.RankinSelberg.TwoBlockDominantGammaDuality
import Langlands.Representation.RankinSelberg.TwoBlockDominantEqualDuality
import Langlands.Representation.RankinSelberg.StableTwist.GammaCharacterChange
import Langlands.Representation.RankinSelberg.HighlyRamified.Duality
import Langlands.Representation.RankinSelberg.SmoothDualPairFactors
import Langlands.Representation.GodementJacquet.TwoBlockAnalyticReversal

/-! # Reflection for a pair of generic representations of distinct ranks -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open LocalFactor LocalFactor.PadicAbelian RankinSelberg.DominantRankTransport

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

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

variable (m : ℕ)
local notation "abv" => normalizedAbsoluteValue T
local notation "qF" => PadicField.TopologicalData.residueCardinality T
local notation "δ" => residueReflection F

private theorem changeSign (ω₁ ω₂ : F.Carrierˣ →* ℂˣ) :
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

variable {V₁ : Type uV} {V₂ : Type uW} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar F.canonicalTopologicalData ψ)
  (ω₁ ω₂ : F.Carrierˣ →* ℂˣ)

/-- The two gamma relations use the same additive character. Their product
after rational reflection contains the two minus-identity signs. -/
def HasReflectedPairGamma (Γ G : RationalFunctions) : Prop :=
  IsPadicSymmetricGammaFactor F ψ μ.val π₂ (smoothContragredient π₁) Γ ∧
  IsPadicSymmetricGammaFactor F ψ μ.val π₁ (smoothContragredient π₂) G ∧
  RatFunc.C ((ω₁ (-1) : ℂ) ^ (n + 1) * (ω₂ (-1) : ℂ) ^ (m + 1)) * G *
    RationalReflection.subst δ Γ = 1

private theorem dualGeneric {k : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (k + 1) F.Carrier) V) (hπ : IsGeneric ψ k π) :
    IsGeneric ψ k (inverseTransposePullback π) :=
  ((T).isGeneric_iff_character (inverseTransposePullback π) (ψ.scale (-1)) ψ).mp
    (HighlyRamified.isGeneric_inverseTransposePullback F ψ π hπ)

set_option maxHeartbeats 3700000 in
private theorem inverseEquation (hmn : m < n) (Γ Gd : RationalFunctions)
    (hΓ : IsPadicSymmetricGammaFactor F ψ μ.val π₂ (inverseTransposePullback π₁) Γ)
    (hGd : IsPadicSymmetricGammaFactor F (ψ.scale (-1)) μ.val π₁ (inverseTransposePullback π₂) Gd) :
    Gd * RationalReflection.subst δ Γ = 1 := by
  have h : IsUnequalRankGammaFactor hmn qF ψ abv μ.val π₂ (inverseTransposePullback π₁) Γ := by
    simpa only [IsPadicSymmetricGammaFactor, hmn.le, ite_true, IsPadicPairGammaFactor,
      IsPairGammaFactor, hmn, dite_true] using hΓ
  have hd : IsUnequalRankGammaFactor hmn qF (ψ.scale (-1)) abv μ.val (inverseTransposePullback π₂)
      (inverseTransposePullback (inverseTransposePullback π₁)) Gd := by
    simpa only [inverseTransposePullback_involutive, IsPadicSymmetricGammaFactor,
      Nat.not_le.mpr hmn, ite_false, IsPadicPairGammaFactor, IsPairGammaFactor, hmn, dite_true] using hGd
  let := unipotentHaar_isMulRightInvariant F.Carrier m
  let ν := unipotentQuotientHaar F.Carrier m
  have hν := unipotentQuotientHaar_isCompatible F.Carrier m
  obtain ⟨ℓ, hℓ⟩ := h.2.1
  obtain ⟨ℓ', hℓ'⟩ := h.2.2.1
  have he := unequalRankGammaEquation_reflection_mul (T).residueCardinality_gt_one
    (coe_residueReflection F) hℓ' (h.2.2.2 ν hν ℓ ℓ' hℓ hℓ')
    (hd.2.2.2 ν hν (firstDualFunctional ψ π₂ ℓ)
      (secondDualFunctional ψ (inverseTransposePullback π₁) ℓ')
      (firstDualFunctional_ne_zero ψ π₂ hℓ)
      (secondDualFunctional_ne_zero ψ (inverseTransposePullback π₁) hℓ'))
  have he' := congrArg (RationalReflection.subst δ) he
  rwa [map_mul, RationalReflection.subst_subst, map_one, mul_comm] at he'

set_option maxHeartbeats 4200000 in
/-- Reflect the equation for the inverse-transpose pair and use character
change at minus one to put both factors at the given character. -/
theorem exists_reflectedPairGamma (hmn : m < n) (hπ₁ : IsGeneric ψ m π₁) (hπ₂ : IsGeneric ψ n π₂)
    (hω₁ : Classification.HasGLCentralCharacter F.Carrier (m + 1) π₁ ω₁)
    (hω₂ : Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω₂) :
    ∃ Γ G : RationalFunctions, HasReflectedPairGamma F n m π₁ π₂ ψ μ ω₁ ω₂ Γ G := by
  let σ₁ := inverseTransposePullback π₁
  let σ₂ := inverseTransposePullback π₂
  have hσ₁ := dualGeneric F ψ π₁ hπ₁
  have hσ₂ := dualGeneric F ψ π₂ hπ₂
  have hΓ := genericSymmetricGammaFactor_isPadic F ψ μ.val μ.property π₂ σ₁ hπ₂ hσ₁
  have hG := genericSymmetricGammaFactor_isPadic F ψ μ.val μ.property π₁ σ₂ hπ₁ hσ₂
  let μ' := negatedSelfDualHaar F ψ μ
  have h₁ := ((T).isGeneric_iff_character π₁ ψ (ψ.scale (-1))).mp hπ₁
  have h₂ := HighlyRamified.isGeneric_inverseTransposePullback F ψ π₂ hπ₂
  have hGd := genericSymmetricGammaFactor_isPadic F (ψ.scale (-1)) μ'.val μ'.property π₁ σ₂ h₁ h₂
  have hchange := genericGamma_characterChange (F := F) ψ μ (-1) μ' π₁ σ₂ ω₁ ω₂⁻¹ hπ₁ hσ₂ hω₁
    (Classification.hasGLCentralCharacter_comp_inverseTranspose hω₂) hG hGd
  rw [changeSign] at hchange
  have he := inverseEquation F n m π₁ π₂ ψ μ hmn _ _ hΓ hGd
  rw [hchange] at he
  exact ⟨_, _, (IsPadicSymmetricGammaFactor.congr_equiv (Representation.Equiv.refl π₂)
    (inverseTransposeSmoothDualEquiv F π₁ hπ₁.2.1 hπ₁.1)).mp hΓ,
    (IsPadicSymmetricGammaFactor.congr_equiv (Representation.Equiv.refl π₁)
      (inverseTransposeSmoothDualEquiv F π₂ hπ₂.2.1 hπ₂.1)).mp hG, he⟩

end Langlands.Shahidi
