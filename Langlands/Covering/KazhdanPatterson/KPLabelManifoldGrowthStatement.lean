import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSpan
import Langlands.Covering.KazhdanPatterson.KPJointLevelEvaluationStatement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Individual growth estimates on the pure archimedean subgroup give
bounded evaluation on every joint level of a label space. -/
def KPLabelManifoldGrowthStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0)
    (V : Finset (Global.FinitePlace K)),
  letI := C.topology
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) (_hne : ν ≠ 0)
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (a : ℝ),
  let F := kpLabelSpace hν C.ε.val B d a
  let R := kpLabelAction hν C.ε.val B d a
  let π := R.comp C.traceFiniteMap
  let U := kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
  let ι := fun v : V => C.traceFiniteInclusion v.val
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension
  ∀ [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)],
  let Γ := kpPureArchimedeanSubgroup C.datum
  let σ := R.comp Γ.subtype
  letI := C.datum.adelicTopology
  ∀ (hσ : IsContinuousRepresentation σ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type) [TopologicalSpace M]
    (J : ModelWithCorners ℝ E M) [ChartedSpace M Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (m : Measure Γ) [IsFiniteMeasureOnCompacts m] (t : ManifoldTestFunction J Γ),
  let Q := KPAutomorphicQuotient C.datum C.rationalLift
  let A := integratedManifoldTestAction J σ hσ m t
  ∀ L : ∀ v, OpenSubgroup (G v),
    let W := kpJointLevel ι U (fun v => (L v).toSubgroup)
    (∃ g : ℕ → Q → ℝ, (∀ i, Continuous (g i) ∧ Integrable (fun x => g i x ^ 2) ν) ∧
      ∀ z ∈ F, (∀ b ∈ W, kpL2RightAction ν hν (C.traceFiniteMap b) z = z) →
        ∃ f : Q → ℂ, Continuous f ∧
          ((∫ b : Γ, (t : Γ → ℂ) b • kpL2RightAction ν hν b.val z ∂m : Lp ℂ 2 ν) : Q → ℂ) =ᵐ[ν] f ∧
          ∃ (i : ℕ) (c : ℝ), ∀ x, ‖f x‖ ≤ c * ‖g i x‖) →
    ∃ (k : Q → F →L[ℂ] ℂ) (g : Q → ℝ), Integrable g ν ∧
      (∀ z ∈ fixedSpace π W, (F.subtypeL (A z) : Q → ℂ) =ᵐ[ν] fun x => k x z) ∧
      (∀ᵐ x ∂ν, ‖k x‖ ^ 2 ≤ g x)

end Langlands.KazhdanPatterson
