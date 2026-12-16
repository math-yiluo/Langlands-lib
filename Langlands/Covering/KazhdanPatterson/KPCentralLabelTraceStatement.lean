import Langlands.Covering.KazhdanPatterson.KPTraceCentralLabels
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

open scoped Manifold ContDiff
open NormalizedTwoCocycle.Extension (projection)
set_option backward.isDefEq.respectTransparency false

/-- For the rank-two KP cover, grouping the discrete summands by common
weak central eigenvalues gives trace class on each label and central sector. -/
def KPCentralLabelTraceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Γ := kpPureArchimedeanSubgroup C.datum
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : ChartedSpace E Γ), LieGroup 𝓘(ℝ, E) ∞ Γ ∧
  ∀ (V : Finset (Global.FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n),
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
    [IsFiniteMeasure ν] (_hne : ν ≠ 0)
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (a : ℝ),
    C.TraceCentralLabels ν hν B d →
  let B' := {X ∈ B | HasKPCentralAction ν hν Ω X}
  let R := kpLabelAction hν C.ε.val B' d a
  let π := R.comp C.traceFiniteMap
  let U := kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
  let ι := fun v : V => C.traceFiniteInclusion v.val
  let τ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
  ∀ D : ∀ v, LocalSplitData (projection (τ v)),
  letI : ∀ v, TopologicalSpace (τ v).Extension := fun v => (D v).topology
  haveI : ∀ v, IsTopologicalGroup (τ v).Extension := fun v => (D v).isTopologicalGroup
  let G := fun v : V => (τ v).Extension
  ∀ [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (hn : ∀ b x, ‖π b x‖ = ‖x‖) (hc : ∀ v x, Continuous fun b => π (ι v b) x),
  let σ := R.comp Γ.subtype
  ∀ (hσ : IsContinuousRepresentation σ)
    [MeasurableSpace Γ] [BorelSpace Γ]
    (m : Measure Γ) [m.IsHaarMeasure] (t : ManifoldTestFunction 𝓘(ℝ, E) Γ),
  let A := integratedManifoldTestAction 𝓘(ℝ, E) σ hσ m t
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
