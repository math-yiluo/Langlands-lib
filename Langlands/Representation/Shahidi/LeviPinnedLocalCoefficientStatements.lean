import Langlands.Representation.Shahidi.LeviLocalCoefficientGammaStatement

/-!
# Pinned local coefficients for Levi-stabilized Jacquet integrals

The statements of `Langlands.Representation.Shahidi.PinnedLocalCoefficientStatements`
restated with the comparison `IsLeviLocalCoefficientGammaComparison`, whose local
coefficient is defined by Jacquet integrals stabilized relative to the upper unipotent
group of the Levi subgroup normalizing the integrated radical. Binders, universes and
hypotheses are those of the published statements.

* `LeviUniformLocalCoefficientGammaStatement`: the measures are chosen before the
  representations (Shahidi 1984, printed page 68);
  `leviLocalCoefficientGamma_of_uniform` derives `LeviLocalCoefficientGammaStatement`
  from it;
* `LeviPinnedLocalCoefficientGammaStatement`: the comparison for every nontrivial unitary
  `ψ`, with all three measures built from the Haar measure on `F` self-dual for `ψ`;
* `LeviPinnedLocalCoefficientEvaluationStatement`: the pinned comparison for one generic
  pair at each pair of ranks, for `ψ` of conductor zero;
* `LeviPinnedLocalCoefficientReductionStatement`: the uniform comparison and the
  evaluation give the pinned comparison.

The module proves only `leviLocalCoefficientGamma_of_uniform`.
-/

noncomputable section

namespace Langlands.Shahidi

open MeasureTheory HarmonicAnalysis Whittaker GeneralLinear RankinSelberg

universe uF uV

/-- Shahidi 1984, Theorem 5.1 (printed page 103), with the remark of printed page 68 that
the normalized measures do not depend on the representations, for Jacquet integrals
stabilized relative to the Levi unipotent groups. Let `ψ` be a unitary
additive character of the p-adic field `F` of conductor zero (the convention of printed
page 70, under which Theorem 5.1 asserts the identity and the existence of the normalized
measures) and `ν` the Haar measure on `F` self-dual for `ψ`.

* For all ranks `m + 1` and `n + 1` there are additive Haar measures `ν_I` and `ν_J` on
  `F` such that, for all irreducible admissible generic `π₁` of `GL_(m+1)(F)` and `π₂` of
  `GL_(n+1)(F)` with central character `ω` of `π₂`, with the product measure of `ν_I`
  for `A(s, π, w_(m,n))` and the product measure of `ν_J` for both Jacquet functionals,
  `C_χ(s, π₁ ⊗ π₂) = ω(-1)^(m+1) γ(s, π₁ × π̃₂, ψ)`.
* For equal ranks `n + 1 ≥ 2` there is an equal-rank measure datum `d` over the integer
  ring, with the normalized absolute value, satisfying the geometric normalization of
  pages 75–77, such that the same comparison holds with the measures `d.intertwining`,
  `d.jacquet` and `d.swappedJacquet` for all such `π₁` and `π₂` of `GL_(n+1)(F)`. -/
def LeviUniformLocalCoefficientGammaStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ),
    F.canonicalTopologicalData.additiveConductor ψ = 0 →
    (∀ (m n : ℕ),
      letI := F.canonicalTopologicalData.topology
      letI := borel F.Carrier
      ∃ νI νJ : AdditiveHaarMeasure F.Carrier,
        ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
          [Module ℂ V₂]
          (π₁ : Representation ℂ (Langlands.GeneralLinear (m + 1) F.Carrier) V₁)
          (π₂ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₂),
          Whittaker.IsGeneric ψ m π₁ → Whittaker.IsGeneric ψ n π₂ →
          ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω →
          IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
            (rectangularMeasure νI (n + 1) (m + 1)) (rectangularMeasure νJ (n + 1) (m + 1))
            (rectangularMeasure νJ (m + 1) (n + 1))) ∧
    (∀ (n : ℕ), 0 < n →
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
        ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
          [Module ℂ V₂]
          (π₁ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₁)
          (π₂ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₂),
          Whittaker.IsGeneric ψ n π₁ → Whittaker.IsGeneric ψ n π₂ →
          ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω →
          IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
            d.intertwining d.jacquet d.swappedJacquet)

/-- Measures chosen before the representations serve each pair of representations, so the
uniform comparison gives `LeviLocalCoefficientGammaStatement`. -/
theorem leviLocalCoefficientGamma_of_uniform
    (h : LeviUniformLocalCoefficientGammaStatement.{uF, uV}) :
    LeviLocalCoefficientGammaStatement.{uF, uV} := by
  intro p _ F ψ ν hψ
  obtain ⟨hall, hequal⟩ := h p F ψ ν hψ
  refine ⟨?_, ?_⟩
  · intro m n V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ ω hω
    obtain ⟨νI, νJ, hν⟩ := hall m n
    exact ⟨νI, νJ, hν π₁ π₂ h₁ h₂ ω hω⟩
  · intro n hn V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ ω hω
    obtain ⟨d, hd, hc⟩ := hequal n hn
    exact ⟨d, hd, hc π₁ π₂ h₁ h₂ ω hω⟩

/-- A derived pinned form of Shahidi 1984, Theorem 5.1 (printed page 103), for Jacquet
integrals stabilized relative to the Levi unipotent groups. The theorem is printed for
`ψ` of conductor zero (printed page 70) with normalized measures whose existence it
asserts; this Library formulation instead allows any conductor and fixes all three
measures to the self-dual product measures. Let `ψ` be a
nontrivial unitary additive character of the p-adic field `F`, of any conductor, and `ν`
the Haar measure on `F` self-dual for `ψ`. For all irreducible admissible generic `π₁`
of `GL_(m+1)(F)` and `π₂` of `GL_(n+1)(F)` with central character `ω` of `π₂`, take the
product measure of `ν` for the intertwining integral `A(s, π, w_(m,n))` and for both
Jacquet functionals. Then the local coefficient exists and
`C_χ(s, π₁ ⊗ π₂) = ω(-1)^(m+1) γ(s, π₁ × π̃₂, ψ)`. -/
def LeviPinnedLocalCoefficientGammaStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (m n : ℕ) {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂]
    (π₁ : Representation ℂ (Langlands.GeneralLinear (m + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₂),
    (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ m π₁) →
    (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ n π₂) →
    ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω →
    letI := F.canonicalTopologicalData.topology
    letI := borel F.Carrier
    IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
      (rectangularMeasure ν.val (n + 1) (m + 1)) (rectangularMeasure ν.val (n + 1) (m + 1))
      (rectangularMeasure ν.val (m + 1) (n + 1))

/-- One pinned evaluation at each pair of ranks. Let `ψ` be a unitary additive character
of the p-adic field `F` of conductor zero and `ν` the Haar measure on `F` self-dual for
`ψ`. For all ranks `m + 1` and `n + 1` there are irreducible admissible generic `π₁` of
`GL_(m+1)(F)` and `π₂` of `GL_(n+1)(F)`, with central character `ω` of `π₂`, for which
the comparison of `LeviPinnedLocalCoefficientGammaStatement` holds. -/
def LeviPinnedLocalCoefficientEvaluationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ),
    F.canonicalTopologicalData.additiveConductor ψ = 0 →
    ∀ (m n : ℕ), ∃ (V₁ V₂ : Type uV) (_ : AddCommGroup V₁) (_ : Module ℂ V₁)
      (_ : AddCommGroup V₂) (_ : Module ℂ V₂)
      (π₁ : Representation ℂ (Langlands.GeneralLinear (m + 1) F.Carrier) V₁)
      (π₂ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) V₂)
      (ω : F.Carrierˣ →* ℂˣ),
      (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ m π₁) ∧
      (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ n π₂) ∧
      Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω ∧
      (letI := F.canonicalTopologicalData.topology
       letI := borel F.Carrier
       IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
        (rectangularMeasure ν.val (n + 1) (m + 1)) (rectangularMeasure ν.val (n + 1) (m + 1))
        (rectangularMeasure ν.val (m + 1) (n + 1)))

/-- The pin: the uniform comparison and one pinned evaluation at each pair of ranks give
the pinned comparison for every nontrivial unitary additive character. -/
def LeviPinnedLocalCoefficientReductionStatement : Prop :=
  LeviUniformLocalCoefficientGammaStatement.{uF, uV} →
    LeviPinnedLocalCoefficientEvaluationStatement.{uF, uV} →
    LeviPinnedLocalCoefficientGammaStatement.{uF, uV}

end Langlands.Shahidi
