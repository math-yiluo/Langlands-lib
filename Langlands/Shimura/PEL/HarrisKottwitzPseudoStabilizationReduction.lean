import Langlands.Shimura.PEL.HarrisKottwitzCentralProjection
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationStatement

/-! # Reduction of Harris pseudo-stabilization to covariant tests -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The weighted trace comparison for tests covariant under the full real centre
whose stable orbital integrals agree for measures of density scale one. -/
def HarrisKottwitzCentrallyCovariantComparison : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  D.IsDivision → (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) → IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  (∀ γ : G, IsSemisimple D C γ → Nonempty (StableClassMeasures D C μ γ)) →
  ∀ {U : Type} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U),
    Langlands.IsAdmissible π → π.IsIrreducible →
  ∀ f₁ f₂ : TestFunction σ χ, IsCentrallyCovariant D f₁ → IsCentrallyCovariant D f₂ →
  (∀ γ : G, IsSemisimple D C γ → ∀ N : StableClassMeasures D C μ γ, N.densityScale = 1 →
    stableOrbitalIntegral D C N f₁.toFun = stableOrbitalIntegral D C N f₂.toFun) →
  (∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    ¬ HasDualInfinitesimalCharacter D C ρ P →
      P.HasTrace μ f₁.toFun 0 ∧ P.HasTrace μ f₂.toFun 0) →
  ∀ (r : ℕ) (P : Fin r → RealRepresentation.{u,v,w,h} D C),
    (Pairwise fun j k => ¬ (P j).IsInfinitesimallyEquivalent (P k)) →
    (∀ j, (P j).IsUnitaryOnNormOne ∧ HasCentralCharacter σ (P j).linearAction χ⁻¹) →
    (∀ Q : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ Q.linearAction χ⁻¹ →
      HasDualInfinitesimalCharacter D C ρ Q → automorphicMultiplicity D C Q π ≠ 0 →
      ∃ j, Q.IsInfinitesimallyEquivalent (P j)) →
  ∀ t₁ t₂ : Fin r → ℂ, (∀ j, (P j).HasTrace μ f₁.toFun (t₁ j)) →
    (∀ j, (P j).HasTrace μ f₂.toFun (t₂ j)) →
    ∑ j, (automorphicMultiplicity D C (P j) π : ℂ) * t₁ j =
      ∑ j, (automorphicMultiplicity D C (P j) π : ℂ) * t₂ j

/-- It suffices to prove the centrally covariant comparison. -/
theorem HarrisKottwitzPseudoStabilizationStatement.of_centrallyCovariant
    (hcompare : HarrisKottwitzCentrallyCovariantComparison.{u,v,w,a,h} D C ρ) :
    HarrisKottwitzPseudoStabilizationStatement.{u,v,w,a,h} D C ρ := by
  intro hdivision hrank hirr χ hχ μ hμ hmeasures U hU hmodule π hadm hπ f₁ f₂
    hf₁ hf₂ hzero r P hdistinct hP hexhaustive t₁ t₂ ht₁ ht₂
  let : Module.Finite ℚ A := D.finite_rat
  let : IsHaarMeasure μ := hμ
  have hstable (γ : G) (hγ : IsSemisimple D C γ) (M : StableClassMeasures D C μ γ) :
      stableOrbitalIntegral D C M f₁.toFun = stableOrbitalIntegral D C M f₂.toFun := by
    obtain ⟨_, h₁nonell, h₁ell⟩ := hf₁ γ hγ M
    obtain ⟨_, h₂nonell, h₂ell⟩ := hf₂ γ hγ M
    by_cases he : IsElliptic D C γ
    · exact (h₁ell he).trans (h₂ell he).symm
    · exact (h₁nonell he).trans (h₂nonell he).symm
  obtain ⟨f₁', f₂', hc₁, hc₂, hstable', htrace⟩ :=
    exists_centrallyCovariant_pair_eq_stableOrbitalIntegral D C μ
      (continuous_coefficientCharacter D ρ hirr χ hχ) f₁ f₂ hstable
  refine hcompare hdivision hrank hirr χ hχ μ hμ hmeasures π hadm hπ f₁' f₂' hc₁ hc₂
    hstable' ?_ r P hdistinct hP hexhaustive t₁ t₂ ?_ ?_
  · intro Q hQ hdual
    obtain ⟨h₁, h₂⟩ := hzero Q hQ hdual
    exact ⟨(htrace Q hQ 0).1.mpr h₁, (htrace Q hQ 0).2.mpr h₂⟩
  · exact fun j => (htrace (P j) (hP j).2 (t₁ j)).1.mpr (ht₁ j)
  · exact fun j => (htrace (P j) (hP j).2 (t₂ j)).2.mpr (ht₂ j)

end Langlands.Shimura.KottwitzReal
