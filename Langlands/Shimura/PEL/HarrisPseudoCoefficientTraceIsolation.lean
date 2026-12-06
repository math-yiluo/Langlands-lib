import Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace

/-! # Trace isolation from Clozel–Delorme pseudo-coefficients

`HarrisDiscreteSeriesPseudoCoefficientStatement`, the pseudo-coefficient on the tempered
spectrum of Clozel–Delorme 1990, §5.2, Corollaire, implies
`HarrisDiscreteSeriesTraceIsolationStatement`: a multiple of the pseudo-coefficient of
`P₀` isolates any prescribed trace on `P₀`. Together with
`harrisDiscreteSeriesPseudoCoefficientReduction` this shows that, given nonvanishing of
characters, the two statements are equivalent. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Pseudo-coefficients on the tempered spectrum give trace isolation. -/
def HarrisTraceIsolationFromPseudoCoefficientStatement : Prop :=
  HarrisDiscreteSeriesPseudoCoefficientStatement.{u,v,w,h} D C →
    HarrisDiscreteSeriesTraceIsolationStatement.{u,v,w,h} D C

/-- Scale the pseudo-coefficient of `P₀` by the prescribed trace `c`. -/
theorem harrisTraceIsolationFromPseudoCoefficient :
    HarrisTraceIsolationFromPseudoCoefficientStatement.{u,v,w,h} D C := by
  intro hPC χ μ hμ P₀ hP₀ hχ _ _ c _
  obtain ⟨f, hf, htrace⟩ := hPC χ μ hμ P₀ hP₀ hχ
  refine ⟨TestFunction.linearCombination (fun _ : Unit => c) (fun _ => f),
    isLeftCompactFinite_linearCombination_unit D C c f hf, ?_, ?_⟩
  · have h1 := htrace P₀ hχ (RealRepresentation.isTempered_of_isDiscreteSeries D C P₀ hP₀)
    rw [ite_eq_left (RealRepresentation.IsEquivalent.refl P₀)] at h1
    have h := RealRepresentation.hasTrace_linearCombination P₀ μ (fun _ : Unit => c)
      (fun _ => f) (fun _ => 1) (fun _ => h1)
    simpa using h
  · intro P hPχ hPt hPP
    have h0 := htrace P hPχ hPt
    rw [ite_eq_right hPP] at h0
    have h := RealRepresentation.hasTrace_linearCombination P μ (fun _ : Unit => c)
      (fun _ => f) (fun _ => 0) (fun _ => h0)
    simpa using h

end Langlands.Shimura.KottwitzReal
