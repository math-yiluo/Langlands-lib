import Langlands.Covering.KazhdanPatterson.KPTraceChamber
import Langlands.Covering.KazhdanPatterson.KPJointLevelSubgroupStatement
import Langlands.Covering.KazhdanPatterson.KPLabelManifoldGrowthStatement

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
open scoped Manifold ContDiff
open NormalizedTwoCocycle.Extension (projection)

/-- On the full archimedean cover, bounds on the selected constant terms
of smooth joint fixed vectors suffice for square-integrable evaluation. -/
def KPLabelChamberEvaluationStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Γ := kpPureArchimedeanSubgroup C.datum
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : ChartedSpace E Γ), LieGroup 𝓘(ℝ, E) ∞ Γ ∧
  ∀ (V : Finset (Global.FinitePlace K))
    (_hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n),
  let Q := KPAutomorphicQuotient C.datum C.rationalLift
  ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
    [IsFiniteMeasure ν] (_hne : ν ≠ 0)
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (a : ℝ),
  let F := kpLabelSpace hν C.ε.val B d a
  let R := kpLabelAction hν C.ε.val B d a
  let π := R.comp C.traceFiniteMap
  let U := kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
  let ι := fun v : V => C.traceFiniteInclusion v.val
  let τ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
  ∀ D : ∀ v, LocalSplitData (projection (τ v)),
  letI : ∀ v, TopologicalSpace (τ v).Extension := fun v => (D v).topology
  haveI : ∀ v, IsTopologicalGroup (τ v).Extension := fun v => (D v).isTopologicalGroup
  let σ := R.comp Γ.subtype
  ∀ (hσ : IsContinuousRepresentation σ) [MeasurableSpace Γ] [BorelSpace Γ]
    (m : Measure Γ) [m.IsHaarMeasure] (t : ManifoldTestFunction 𝓘(ℝ, E) Γ),
  let A := integratedManifoldTestAction 𝓘(ℝ, E) σ hσ m t
  ∀ (L : ∀ v, OpenSubgroup (τ v).Extension) (H : C.TraceChamber),
    let W := kpJointLevel ι U (fun v => (L v).toSubgroup)
    (∀ N : ℕ, ∃ g : ℕ → Q → ℝ, (∀ i, (∀ x, 1 ≤ ‖g i x‖) ∧ Continuous (g i) ∧
        Integrable (fun x => g i x ^ 2) ν) ∧
      ∀ z ∈ F, (∀ b ∈ W, kpL2RightAction ν hν (C.traceFiniteMap b) z = z) →
        ∀ f : Q → ℂ, C.TraceSmooth N f → (z : Q → ℂ) =ᵐ[ν] f →
          ∃ (i : ℕ) (c : ℝ), ∀ x, ‖H.mainTerm f x‖ ≤ c * ‖g i x‖) →
    ∃ (k : Q → F →L[ℂ] ℂ) (g : Q → ℝ), Integrable g ν ∧
      (∀ z ∈ fixedSpace π W, (F.subtypeL (A z) : Q → ℂ) =ᵐ[ν] fun x => k x z) ∧
      (∀ᵐ x ∂ν, ‖k x‖ ^ 2 ≤ g x)

end Langlands.KazhdanPatterson
