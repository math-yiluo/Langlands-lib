import Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs
import Langlands.Shimura.PEL.HarrisEulerPoincareTraceReduction
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence

/-! # Clozel–Delorme pseudo-coefficients from trace isolation and nonvanishing

`HarrisDiscreteSeriesPseudoCoefficientStatement` follows from two statements about the
traces of left `K_∞`-finite test functions on the Harris similitude group:

* `HarrisDiscreteSeriesTraceIsolationStatement`: the trace of a left `K_∞`-finite test
  function on an essentially discrete-series representation `P₀` is also the trace of a
  left `K_∞`-finite test function whose trace vanishes on every tempered representation
  inequivalent to `P₀` (the Paley–Wiener content of Clozel–Delorme 1985, Proposition 1.1);
* `HarrisCharacterNonvanishingStatement`: every representation with central character
  `χ⁻¹` has a left `K_∞`-finite test function with nonzero trace.

The reduction rescales the isolating test function by the inverse of its trace on `P₀`
and transports the trace along equivalences. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.FiniteVectors

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open scoped Classical

universe u v w h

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

/-- Trace isolation of an essentially discrete-series representation `P₀` with central
character `χ⁻¹`: whenever a left `K_∞`-finite test function `f` has trace `c` on `P₀`,
some left `K_∞`-finite test function `g` has trace `c` on `P₀` and trace `0` on every
tempered representation with central character `χ⁻¹` that is not equivalent to `P₀`. -/
def HarrisDiscreteSeriesTraceIsolationStatement : Prop :=
  ∀ χ : Subgroup.center G →* ℂˣ, ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C,
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    ∀ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun →
    ∀ c : ℂ, P₀.HasTrace μ f.toFun c →
    ∃ g : TestFunction σ χ,
      IsLeftCompactFinite D C g.toFun ∧ P₀.HasTrace μ g.toFun c ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        ¬ P.IsEquivalent P₀ → P.HasTrace μ g.toFun 0

/-- Nonvanishing of characters on left `K_∞`-finite test functions: every representation
`P` with central character `χ⁻¹` has a left `K_∞`-finite test function, covariant by `χ`,
whose trace on `P` against `μ` is a nonzero number. -/
def HarrisCharacterNonvanishingStatement : Prop :=
  ∀ χ : Subgroup.center G →* ℂˣ, ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C,
    HasCentralCharacter σ P.linearAction χ⁻¹ →
    ∃ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun ∧
      ∃ c : ℂ, c ≠ 0 ∧ P.HasTrace μ f.toFun c

/-- Trace isolation and nonvanishing of characters give the Clozel–Delorme
pseudo-coefficients on the tempered spectrum. -/
def HarrisDiscreteSeriesPseudoCoefficientReductionStatement : Prop :=
  HarrisDiscreteSeriesTraceIsolationStatement.{u,v,w,h} D C →
    HarrisCharacterNonvanishingStatement.{u,v,w,h} D C →
    HarrisDiscreteSeriesPseudoCoefficientStatement.{u,v,w,h} D C

/-- The test function `a • g`, written as a one-term linear combination, is left
`K_∞`-finite when `g` is. -/
theorem isLeftCompactFinite_linearCombination_unit {χ : Subgroup.center G →* ℂˣ}
    (a : ℂ) (g : TestFunction σ χ) (hg : IsLeftCompactFinite D C g.toFun) :
    IsLeftCompactFinite D C
      (TestFunction.linearCombination (fun _ : Unit => a) (fun _ => g)).toFun := by
  have heq : (TestFunction.linearCombination (fun _ : Unit => a) (fun _ => g)).toFun =
      a • g.toFun := by
    funext x
    simp [TestFunction.linearCombination_apply]
  rw [heq]
  exact hg.smul a

/-- The reduction: rescale the isolating test function by the inverse of its nonzero trace
on `P₀`. -/
theorem harrisDiscreteSeriesPseudoCoefficientReduction :
    HarrisDiscreteSeriesPseudoCoefficientReductionStatement.{u,v,w,h} D C := by
  intro hI hN χ μ hμ P₀ hP₀ hχ
  obtain ⟨f, hf, c, hc, hfc⟩ := hN χ μ hμ P₀ hχ
  obtain ⟨g, hg, hgc, hg0⟩ := hI χ μ hμ P₀ hP₀ hχ f hf c hfc
  refine ⟨TestFunction.linearCombination (fun _ : Unit => c⁻¹) (fun _ => g),
    isLeftCompactFinite_linearCombination_unit D C c⁻¹ g hg, ?_⟩
  intro P hPχ hPt
  split_ifs with hPP
  · have h := RealRepresentation.hasTrace_linearCombination P μ (fun _ : Unit => c⁻¹)
      (fun _ => g) (fun _ => c) (fun _ => (hPP.hasTrace_iff μ g.toFun c).mpr hgc)
    simpa [inv_mul_cancel₀ hc] using h
  · have h := RealRepresentation.hasTrace_linearCombination P μ (fun _ : Unit => c⁻¹)
      (fun _ => g) (fun _ => 0) (fun _ => hg0 P hPχ hPt hPP)
    simpa using h

end Langlands.Shimura.KottwitzReal
