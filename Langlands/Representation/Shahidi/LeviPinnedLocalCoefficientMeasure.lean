import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientStatements
import Langlands.Representation.Shahidi.LeviLocalCoefficientPadic
import Langlands.Representation.RankinSelberg.UnequalRankDualCharacterChange

/-! # Fixing the Levi-normalized coefficient measure at conductor zero -/

noncomputable section

namespace Langlands.Shahidi

open MeasureTheory HarmonicAnalysis Whittaker RankinSelberg LocalFactor.PadicAbelian
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- For an additive character of conductor zero, the uniform comparison and one
evaluation at the prescribed measures give the comparison for every generic pair. -/
theorem leviPinnedLocalCoefficient_conductorZero
    (hUniform : LeviUniformLocalCoefficientGammaStatement.{uF, uV})
    (hEvaluation : LeviPinnedLocalCoefficientEvaluationStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : SelfDualHaar F.canonicalTopologicalData ψ)
    (hψ : F.canonicalTopologicalData.additiveConductor ψ = 0) (m n : ℕ) :
    letI := F.canonicalTopologicalData.topology
    letI := borel F.Carrier
    ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
      (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂),
      IsGeneric ψ m π₁ → IsGeneric ψ n π₂ →
      ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω →
      IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
        (rectangularMeasure ν.val (n + 1) (m + 1)) (rectangularMeasure ν.val (n + 1) (m + 1))
        (rectangularMeasure ν.val (m + 1) (n + 1)) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  let := T.sigmaCompactSpace
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  obtain ⟨νI, νJ, hν⟩ := (hUniform p F ψ ν hψ).1 m n
  let a := Measure.addHaarScalarFactor νI.measure ν.val.measure ^ ((n + 1) * (m + 1))
  let b := Measure.addHaarScalarFactor νJ.measure ν.val.measure ^ ((n + 1) * (m + 1))
  have ha : a ≠ 0 := pow_ne_zero _ (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hb : b ≠ 0 := pow_ne_zero _ (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hI : rectangularMeasure νI (n + 1) (m + 1) =
      a • rectangularMeasure ν.val (n + 1) (m + 1) :=
    rectangularMeasure_eq_smul _ (Measure.isAddLeftInvariant_eq_smul _ _) _ _
  have hJ : rectangularMeasure νJ (n + 1) (m + 1) =
      b • rectangularMeasure ν.val (n + 1) (m + 1) :=
    rectangularMeasure_eq_smul _ (Measure.isAddLeftInvariant_eq_smul _ _) _ _
  have hJ' : rectangularMeasure νJ (m + 1) (n + 1) =
      b • rectangularMeasure ν.val (m + 1) (n + 1) := by
    unfold b
    rw [Nat.mul_comm (n + 1)]
    exact rectangularMeasure_eq_smul _ (Measure.isAddLeftInvariant_eq_smul _ _) _ _
  have ha1 : a = 1 := by
    obtain ⟨U₁, U₂, _, _, _, _, ρ₁, ρ₂, ω, h₁, h₂, hω, C, G, hC, hG, he⟩ :=
      hEvaluation p F ψ ν hψ m n
    obtain ⟨C', G', hC', hG', he'⟩ := hν ρ₁ ρ₂ h₁ h₂ ω hω
    have hCC' : C' = C := by rw [he', he, hG'.unique hG]
    have hScaled := leviShahidiLocalCoefficient_smul_measure F ρ₁ ρ₂ hC ha hb
    rw [← hI, ← hJ, ← hJ'] at hScaled
    have hEq := PadicField.TopologicalData.IsLeviShahidiLocalCoefficient.unique
      h₁.2.1.1 h₂.2.1.1 hScaled hC'
    rw [hCC'] at hEq
    obtain ⟨⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hn₁, hn₂⟩, hC⟩ := hC
    have hne : C ≠ 0 := IsLeviLocalCoefficient.ne_zero (hC ℓ₁ hℓ₁ ℓ₂ hℓ₂ hn₁ hn₂)
    have hMul : RatFunc.C (a : ℂ)⁻¹ * C = RatFunc.C (1 : ℂ) * C := by
      simpa only [RatFunc.smul_eq_C_mul, map_one, one_mul] using hEq
    have haC := (RatFunc.C_injective (mul_right_cancel₀ hne hMul) : (a : ℂ)⁻¹ = 1)
    exact_mod_cast (inv_eq_one.mp haC)
  intro V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ ω hω
  obtain ⟨C, G, hC, hG, he⟩ := hν π₁ π₂ h₁ h₂ ω hω
  rw [hI, ha1, one_smul, hJ, hJ'] at hC
  have hScaled := leviShahidiLocalCoefficient_smul_measure F π₁ π₂ hC one_ne_zero (inv_ne_zero hb)
  rw [one_smul, NNReal.coe_one, Complex.ofReal_one, inv_one, one_smul, smul_smul,
    inv_mul_cancel₀ hb, one_smul, smul_smul, inv_mul_cancel₀ hb, one_smul] at hScaled
  exact ⟨C, G, hScaled, hG, he⟩

end Langlands.Shahidi
