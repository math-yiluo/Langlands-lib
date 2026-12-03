import Langlands.Global.EisensteinEvaluationMatrix
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrable evaluation coordinates on an open set -/

noncomputable section

open Filter MeasureTheory Set

set_option autoImplicit false

namespace Langlands.Analysis

/-- In a finite-dimensional space of continuous functions determined by
their restriction to an open set, almost everywhere integrable evaluations
on that set give integrable coordinates for the family. -/
def FiniteFunctionSpaceIntegrableCoordinatesStatement : Prop :=
  ∀ (X Ω : Type*) [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Ω] (ν : Measure X) [ν.IsOpenPosMeasure] (μ : Measure Ω)
    (U : Set X), IsOpen U →
  ∀ (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W],
    (∀ g : W, ContinuousOn (g : X → ℂ) U) →
    (∀ g : W, EqOn (g : X → ℂ) 0 U → g = 0) →
  ∀ (f : Ω → W),
    (∀ᵐ x ∂ν.restrict U, Integrable (fun y => (f y : X → ℂ) x) μ) →
    ∃ (p : Fin (Module.finrank ℂ W) → U)
      (e : W ≃ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ)),
      (∀ g j, e g j = (g : X → ℂ) (p j)) ∧ ∀ j, Integrable (fun y => e (f y) j) μ

theorem finiteFunctionSpaceIntegrableCoordinates :
    FiniteFunctionSpaceIntegrableCoordinatesStatement := by
  intro X Ω _ _ _ _ ν _ μ U hU W _ hC hdet f hi
  let Good := {x : X // x ∈ U ∧ Integrable (fun y => (f y : X → ℂ) x) μ}
  let E : W →ₗ[ℂ] (Good → ℂ) := (LinearMap.funLeft ℂ ℂ (fun x : Good => x.val)).comp W.subtype
  have hE : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot]
    refine LinearMap.ker_eq_bot'.mpr fun g hg => ?_
    apply hdet g
    have hzero : (g : X → ℂ) =ᵐ[ν.restrict U] 0 := by
      filter_upwards [ae_restrict_mem (μ := ν) hU.measurableSet, hi] with x hx hxi
      exact congrFun hg (⟨x, hx, hxi⟩ : Good)
    exact Measure.eqOn_open_of_ae_eq hzero hU (hC g) continuousOn_const
  obtain ⟨p, e, he⟩ := Global.EisensteinJet.exists_evaluationEquiv E hE
  refine ⟨fun j => ⟨(p j).val, (p j).property.1⟩, e, he, fun j => ?_⟩
  simp_rw [he]
  exact (p j).property.2

end Langlands.Analysis
