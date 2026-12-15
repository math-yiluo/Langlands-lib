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

/-- A labelled positive test in a fixed central sector gives an outside-fixed
trace-class operator under joint level evaluation bounds. -/
def KPLabelManifoldTestStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0)
    (V : Finset (Global.FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n),
  letI := C.topology
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (a : ℝ),
  let B' := {X ∈ B | HasKPCentralAction ν hν Ω X}
  let F := kpLabelSpace hν C.ε.val B' d a
  let R := kpLabelAction hν C.ε.val B' d a
  let π := R.comp C.traceFiniteMap
  let U := kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
  let ι := fun v : V => C.traceFiniteInclusion v.val
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension
  ∀ [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (hn : ∀ b x, ‖π b x‖ = ‖x‖) (hc : ∀ v x, Continuous fun b => π (ι v b) x),
  let Γ := kpPureArchimedeanSubgroup C.datum
  let σ := R.comp Γ.subtype
  letI := C.datum.adelicTopology
  ∀ (hσ : IsContinuousRepresentation σ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type) [TopologicalSpace M]
    (J : ModelWithCorners ℝ E M) [ChartedSpace M Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (m : Measure Γ) [IsFiniteMeasureOnCompacts m] (t : ManifoldTestFunction J Γ),
  let A := integratedManifoldTestAction J σ hσ m t
  (∀ L : ∀ v, OpenSubgroup (G v), (∀ v, IsCompact (L v : Set (G v))) →
    let W := kpJointLevel ι U (fun v => (L v).toSubgroup)
    ∃ (k : KPAutomorphicQuotient C.datum C.rationalLift → F →L[ℂ] ℂ)
      (g : KPAutomorphicQuotient C.datum C.rationalLift → ℝ), Integrable g ν ∧
      (∀ z ∈ fixedSpace π W, (F.subtypeL (A z) : _ → ℂ) =ᵐ[ν] fun x => k x z) ∧
      (∀ᵐ x ∂ν, ‖k x‖ ^ 2 ≤ g x)) →
  ∀ f : ∀ v, SchwartzBruhat (G v),
  let T := kpFiniteTests π ι μ hn hc f (Finset.univ : Finset V).toList ∘L
    ((A.adjoint ∘L A) ∘L (fixedSpace π U).starProjection)
  let Z := kpLabelExtension hν C.ε.val B' d a T
  IsTraceClass T ∧ IsTraceClass Z ∧ (∀ x, Z x ∈ discretePart (kpL2RightAction ν hν)) ∧
    (∀ x, Z x ∈ kpGenuineL2 ν hν C.ε.val) ∧ (∀ x, Z x ∈ kpCentralEigenspace hν Ω) ∧
    (∀ w : {v // v ∉ V}, ∀ b ∈ (C.tameSplit w.val (hv w)).lift.range, ∀ x,
      kpL2RightAction ν hν (kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs b)
        (Z x) = Z x) ∧
    ∀ X ∈ B', kpDiscreteTraceWeight B Z X = kpDiscreteTraceWeight B' Z X

end Langlands.KazhdanPatterson
