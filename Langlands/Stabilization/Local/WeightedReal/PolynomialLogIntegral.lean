import Langlands.Stabilization.Local.WeightedReal.RealPolynomialSublevel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Integrating products of logarithms of varying real polynomial norms -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The local real logarithmic weight in Arthur's Lemma 6.1. -/
def polynomialLogWeight {E ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (p : ∀ i, E → F i) (x : E) : ℝ :=
  ∏ i, Real.log ‖p i x‖

/-- Absolute integrability and continuity in a parameter of the polynomials
and of the amplitude, on a fixed relatively compact measurable region. -/
def PolynomialLogIntegralStatement (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ι : Type*) [Fintype ι] (F : ι → Type*)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ (d : ℕ) (p : Y → ∀ i, E → F i),
    (∀ i, Continuous fun z : Y × E => p z.1 i z.2) →
    (∀ y i, PolynomialOnLines d (p y i)) → (∀ y i, ∃ x, p y i x ≠ 0) →
    ∀ (a : Y → E → ℂ), Continuous (Function.uncurry a) →
    ∀ (K B : Set E), IsCompact K → MeasurableSet B → B ⊆ K →
      (∀ y, IntegrableOn (fun x => a y x * (polynomialLogWeight (p y) x : ℂ)) B μ) ∧
      Continuous (fun y => ∫ x in B, a y x * (polynomialLogWeight (p y) x : ℂ) ∂μ)

#check polynomialLogWeight
#check PolynomialLogIntegralStatement

end Langlands.Stabilization.Local.WeightedReal
