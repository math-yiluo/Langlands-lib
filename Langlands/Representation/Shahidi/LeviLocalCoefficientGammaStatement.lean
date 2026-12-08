import Langlands.Representation.Shahidi.LeviLocalCoefficient

/-!
# Shahidi's Theorem 5.1 for Levi-stabilized Jacquet integrals

`LocalCoefficientGammaStatement` restated with the local coefficient
`IsLeviShahidiLocalCoefficient`, whose Jacquet integrals are stabilized relative to the
upper unipotent group of the Levi subgroup normalizing the integrated radical. Binders,
universes, hypotheses and the measure normalization are those of the published statement.
-/

noncomputable section

namespace Langlands.Shahidi

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Whittaker GeneralLinear RankinSelberg
  QuotientIntegration

universe uF uV

/-- Shahidi 1984, Theorem 5.1 (printed page 103), with the measure normalization of
pages 75–77 and the Jacquet integrals stabilized relative to the Levi unipotent groups.
Let `ψ` be a unitary additive character of the p-adic field `F` whose largest trivial
ideal is `O` (page 70), `ν` the Haar measure on `F` self-dual for `ψ`, `π₁`, `π₂`
irreducible admissible generic representations of `GL_(m+1)(F)` and `GL_(n+1)(F)`, and
`ω` the central character of `π₂`.

* For all ranks, there are additive Haar measures `ν_I` and `ν_J` on `F` such that, with
  the product measure of `ν_I` for `A(s, π, w_(m,n))` and the product measure of the same
  `ν_J` for both Jacquet functionals, `C_χ(s, π₁ ⊗ π₂) = ω(-1)^(m+1) γ(s, π₁ × π̃₂, ψ)`.
* For equal ranks `n + 1 ≥ 2`, there is an equal-rank measure datum `d` over the integer
  ring, with the normalized absolute value, satisfying the geometric normalization of
  pages 75–77, such that the same comparison holds with the measures `d.intertwining`,
  `d.jacquet` and `d.swappedJacquet`. -/
def LeviLocalCoefficientGammaStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ),
    F.canonicalTopologicalData.additiveConductor ψ = 0 →
    (∀ (m n : ℕ)
      {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (π₁ : Representation ℂ (Langlands.GeneralLinear (m + 1) F.Carrier) V₁)
      (π₂ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₂),
      (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ m π₁) →
      (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ n π₂) →
      ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω →
      letI := F.canonicalTopologicalData.topology
      letI := borel F.Carrier
      ∃ νI νJ : AdditiveHaarMeasure F.Carrier,
        IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
          (rectangularMeasure νI (n + 1) (m + 1)) (rectangularMeasure νJ (n + 1) (m + 1))
          (rectangularMeasure νJ (m + 1) (n + 1))) ∧
    (∀ (n : ℕ), 0 < n →
      ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (π₁ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₁)
      (π₂ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₂),
      (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ n π₁) →
      (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ n π₂) →
      ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω →
      letI := F.canonicalTopologicalData.topology
      haveI := localCoefficientGammaTopologicalRing F.canonicalTopologicalData
      letI := borel F.Carrier
      letI := borel F.Carrierˣ
      letI := borel (Langlands.GeneralLinear n F.Carrier)
      haveI : BorelSpace (Langlands.GeneralLinear n F.Carrier) := ⟨rfl⟩
      letI := borel (Langlands.GeneralLinear (n + 1) F.Carrier)
      letI := borel (upperUnipotent n F.Carrier)
      haveI : BorelSpace (upperUnipotent n F.Carrier) := ⟨rfl⟩
      letI := borel (upperUnipotent (n + 1) F.Carrier)
      letI := borel (KirillovQuotient n F.Carrier)
      haveI : BorelSpace (KirillovQuotient n F.Carrier) := ⟨rfl⟩
      letI := borel (GeneralLinearGroup.integralSubgroup (Fin (n + 1))
        F.canonicalTopologicalData.Integers)
      letI := borel (Langlands.GeneralLinear ((n + 1) + (n + 1)) F.Carrier)
      ∃ d : EqualRankMeasureData F.canonicalTopologicalData.Integers n,
        IsEqualRankGeometricNormalized ψ F.canonicalTopologicalData.shahidiAbsoluteValue d ∧
        IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
          d.intertwining d.jacquet d.swappedJacquet)

end Langlands.Shahidi
