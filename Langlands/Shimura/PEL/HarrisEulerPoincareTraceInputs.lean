import Langlands.Shimura.PEL.HarrisKottwitzRealInputs

/-! # Inputs of Kottwitz's Lemma 3.2 for the Harris similitude group

Four propositions about the real points of the Harris similitude group from which
the summed form of Kottwitz's Lemma 3.2, `HarrisEulerPoincareTraceStatement`, follows:
the Euler–Poincaré function of Clozel and Delorme with fixed central character, the
determination of traces by tempered traces, the relative Lie algebra cohomology of
the members of the discrete-series packet, and its vanishing for the other tempered
representations. The file states them and does not prove them. -/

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
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The Euler–Poincaré function of Clozel and Delorme with fixed central character:
a test function, covariant under the whole real centre by the central character `χ`
of the coefficients, whose trace on every representation with central character
`χ⁻¹` is the Euler–Poincaré characteristic of its relative Lie algebra cohomology
with coefficients in `ξ`. -/
def HarrisEulerPoincareFunctionStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
    ∃ f : TestFunction σ χ, IsCentrallyCovariant D f ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
        P.HasTrace μ f.toFun (eulerPoincare D C ρ P)

/-- Tempered traces determine traces: a centrally covariant test function whose
trace is `0` on every tempered representation with central character `χ⁻¹` has no
trace other than `0` on any representation with central character `χ⁻¹`. -/
def HarrisTemperedTraceDeterminationStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, IsCentrallyCovariant D f →
    (∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
      P.IsTempered μ → P.HasTrace μ f.toFun 0) →
    ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
      ∀ c : ℂ, P.HasTrace μ f.toFun c → c = 0

/-- The relative Lie algebra cohomology of a member of the discrete-series packet
with coefficients in `ξ` has dimension `|π₀(G/Z(ℝ))|` in degree `n - 1` and
vanishes in every other degree. -/
def HarrisPacketCohomologyStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P →
    ∀ i : ℕ, Module.finrank ℂ (relativeCohomology D C ρ P i) =
      if i = n - 1 then componentCount σ else 0

/-- The relative Lie algebra cohomology with coefficients in `ξ` of a tempered
representation with central character `χ⁻¹` that is not a member of the
discrete-series packet vanishes in every degree. -/
def HarrisTemperedCohomologyVanishingStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsTempered μ → ¬ IsPacketMember D C ρ μ χ P →
    ∀ i : ℕ, Subsingleton (relativeCohomology D C ρ P i)

/-- The four inputs together. -/
def HarrisEulerPoincareTraceInputsStatement [FiniteDimensional L W] : Prop :=
  HarrisEulerPoincareFunctionStatement.{u,v,w,a,h} D C ρ ∧
  HarrisTemperedTraceDeterminationStatement.{u,v,w,h} D C ∧
  HarrisPacketCohomologyStatement.{u,v,w,a,h} D C ρ ∧
  HarrisTemperedCohomologyVanishingStatement.{u,v,w,a,h} D C ρ

end Langlands.Shimura.KottwitzReal
