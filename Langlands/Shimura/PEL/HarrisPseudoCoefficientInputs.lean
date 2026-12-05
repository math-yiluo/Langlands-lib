import Langlands.Shimura.PEL.HarrisKottwitzRealInputs
import Langlands.Representation.FunctionAction
import Langlands.Representation.FiniteVectors

/-! # Two inputs for the Harris signed pseudo-coefficients

The existence of a `K_∞`-finite pseudo-coefficient of an essentially discrete-series
representation of the Harris similitude group, with its traces on tempered
representations (Clozel–Delorme 1985, Proposition 1.1), and the passage of integral
traces supported at the dual infinitesimal character from tempered representations to
all irreducible admissible representations (Kottwitz 1992, printed p. 657). The file
states them and does not prove them. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.FiniteVectors

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open scoped Classical

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Finiteness under left translation by `K_∞`: the translates `g ↦ f(k⁻¹g)`,
`k ∈ K_∞`, span a finite-dimensional space of functions. -/
abbrev IsLeftCompactFinite (f : G → ℂ) : Prop :=
  IsFiniteVector (Langlands.FunctionAction.functionRepresentation (D.archimedeanCentralizer C) G) f

/-- Clozel–Delorme pseudo-coefficients on the tempered spectrum: every essentially
discrete-series representation `P₀` with central character `χ⁻¹` has a `K_∞`-finite test
function, compactly supported on the norm-one section and covariant by `χ` under the positive
real scalars, whose trace against `μ` is `1` on `P₀` and `0` on every other tempered
representation with central character `χ⁻¹`. -/
def HarrisDiscreteSeriesPseudoCoefficientStatement : Prop :=
  ∀ χ : Subgroup.center G →* ℂˣ, ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C,
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    ∃ f : TestFunction σ χ,
      IsLeftCompactFinite D C f.toFun ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        P.HasTrace μ f.toFun (if P.IsEquivalent P₀ then 1 else 0)

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The trace of `f` on `P` vanishes unless `P` has the infinitesimal character of the
contragredient coefficient, and is an integer if it has. Each assertion includes the
trace-class property of the integrated operator. -/
def HasIntegralDualTraces (μ : Measure G₁) (f : G → ℂ)
    (P : RealRepresentation.{u,v,w,h} D C) : Prop :=
  (¬ HasDualInfinitesimalCharacter D C ρ P → P.HasTrace μ f 0) ∧
  (HasDualInfinitesimalCharacter D C ρ P → ∃ z : ℤ, P.HasTrace μ f (z : ℂ))

/-- Integral traces supported at the dual infinitesimal character pass from the tempered
representations with central character `χ⁻¹` to all irreducible admissible representations
with central character `χ⁻¹`, for `K_∞`-finite test functions. -/
def HarrisIntegralTraceExtensionStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun →
    (∀ P : RealRepresentation.{u,v,w,h} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
      HasIntegralDualTraces D C ρ μ f.toFun P) →
    ∀ P : RealRepresentation.{u,v,w,h} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → HasIntegralDualTraces D C ρ μ f.toFun P

end Langlands.Shimura.KottwitzReal
