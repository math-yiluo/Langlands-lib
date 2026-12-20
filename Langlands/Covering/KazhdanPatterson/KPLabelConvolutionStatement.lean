import Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionStatement
import Langlands.Covering.KazhdanPatterson.KPJointCoverIntegral

/-! # The convolution giving a linear covering test on a label -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.Archimedean Langlands.UnitaryOccurrence KPArchRadial KPTraceCoverData
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical Manifold ContDiff
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Both subgroup Haar comparisons are made before any label is chosen. -/
def KPLabelConvolutionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let Y := kpFiniteAdelicCover C.datum
  let Z := C.datum.cocycle.Extension
  haveI : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K 2).X.hom := by
    have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin 2)).smooth
    infer_instance
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  letI : MeasurableSpace Z := borel _
  haveI : BorelSpace Z := ⟨rfl⟩
  haveI : LocallyCompactSpace Z := cov.locallyCompactSpace
  haveI : T2Space Z := cov.t2Space
  haveI : LocallyCompactSpace Y := (finiteProjection_cover C.datum C.levels C.proj).locallyCompactSpace
  haveI : SecondCountableTopology Y := by
    have : SecondCountableTopology Z := cov.secondCountableTopology
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  haveI : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
  ∀ [MeasurableSpace Γ] [BorelSpace Γ] (β : Measure Γ) [β.IsHaarMeasure]
    [MeasurableSpace Y] [BorelSpace Y] (η : Measure Y) [η.IsHaarMeasure]
    (V : Finset (FinitePlace K)) (hV : V.Nonempty)
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
  let τ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
  let G := fun v : V => (τ v).Extension
  ∀ S : ∀ v, LocalSplitData (projection (τ v)),
  letI : ∀ v, TopologicalSpace (G v) := fun v => (S v).topology
  haveI : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology _ (S v)
  ∀ [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] (m : ∀ v, Measure (G v))
    [∀ v, (m v).IsHaarMeasure],
  let c := C.jointCoverMass V hv hV S η m *
    (coverAssembly C.datum C.levels C.proj).scale β η (coverHaarMeasure cov)
  0 < c ∧
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Γ]
    (b : ManifoldTestFunction 𝓘(ℝ, E) Γ),
    (∀ a x, b.val (kpPureArchimedeanInl C.datum a * x) = (C.ε.val a : ℂ)⁻¹ * b.val x) →
  ∀ u : ∀ v, SchwartzBruhat (G v),
    (∀ v a x, u v (inl (τ v) a * x) =
      ((kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val a : ℂ)⁻¹ * u v x) →
  let t := kpJointFiniteCover C V (fun v => u v)
  ∃ k : Z → ℂ, Continuous k ∧ HasCompactSupport k ∧
    (∀ a x, k (inl C.datum.cocycle a * x) = (C.ε.val a : ℂ)⁻¹ * k x) ∧
    (∀ (g : Γ) (y : Y), k (g.val * y.val) = b.val g * finiteCoverTensor C.datum C.ε.val⁻¹ t y) ∧
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (a : ℝ),
    let M := kpLabelSpace hν C.ε.val B d a
    let R := kpLabelAction hν C.ε.val B d a
    let π := R.comp C.traceFiniteMap
    let σ := R.comp Γ.subtype
    let ι := fun v : V => C.traceFiniteInclusion v.val
    let U := kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
    ∀ (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ v x, Continuous fun g => π (ι v g) x)
      (hσ : IsContinuousRepresentation σ),
    let L := integratedManifoldTestAction 𝓘(ℝ, E) σ hσ β b
    let T := kpFiniteTests π ι m hn hc u (Finset.univ : Finset V).toList ∘L
      (L ∘L (fixedSpace π U).starProjection)
    ∀ x, kpLabelExtension hν C.ε.val B d a T x = (c : ℂ) •
      kpTraceCoverIntegral C.datum C.levels C.proj C.rationalLift hν k (M.starProjection x)

end Langlands.KazhdanPatterson
