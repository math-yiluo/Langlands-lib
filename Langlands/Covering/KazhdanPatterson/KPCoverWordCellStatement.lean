import Langlands.Covering.KazhdanPatterson.KPJointCoverCell
import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordStatement

/-! # Covering word periods and the complementary cell integral -/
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

open _root_.MeasureTheory.Measure Langlands.QuotientIntegration Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.GeneralLinearGroupPoints JacquetLanglands BaseChange RankTwoMoments
open Langlands.Analysis.OperatorIdeals Filter
open scoped _root_.Topology NNReal CategoryTheory.MonObj
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology

/-- The split normalization of the full convolution recovers the discrete
trace after complementary cell subtraction, for all outside words. -/
def KPCoverWordCellStatement : Prop :=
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
  haveI : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
  let M := Z ⧸ kpSplitCentreLift C.datum
  let hr := (by decide : (2 : ℕ) ≠ 0)
  let d := kpTraceCoverSplit C.datum C.levels C.proj hr (fun b => Subtype.ext b.property)
  let G₀ := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
  haveI : AlgebraicGeometry.IsAffine G₀.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
  haveI : AlgebraicGeometry.Smooth G₀.X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
  let N := AdelicGL.determinantNormOne K 2
  let Δ := adelicDeterminantNormOneRational K 2
  ∀ [LocallyCompactSpace (↥N)] [SecondCountableTopology (↥N)] [MeasurableSpace (↥N)] [BorelSpace (↥N)]
    [MeasurableSpace M] [BorelSpace M]
    (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (β : Measure M),
  let δ := Measure.map (normOneAdelicHomeomorph K 2) (Measure.haar : Measure (normOneSubgroup K G₀))
  ∀ (hβ : C.ProjectionMeasure δ β) (A : C.CoverPeriodModel hν β) [IsFiniteMeasure A.volume]
    (p : PeriodCells (LeftQuotient (kpSplitCentreRationalSubgroup C.datum C.rationalLift)))
    (D : ℝ → Set (LeftQuotient Δ)), (∀ i, MeasurableSet (D i)) → (∀ i, IsCompact (D i)) →
    Tendsto (fun i => ordinaryPeriodMeasure K 1 (D i)ᶜ) atTop (𝓝 0) →
  haveI := hβ.1
  haveI : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).1
  haveI : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).2
  haveI := d.symm.isHaarMeasure_map (α.prod β)
  let c := (haarScalarFactor ((α.prod β).map d.symm) (coverHaarMeasure cov) : ℝ)
  0 < c ∧
  ∀ (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
  let τ := fun v : FinitePlace K => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
  ∀ u : ∀ v : V, (τ v.val).Extension → ℂ,
    (∀ v a x, u v (inl (τ v.val) a * x) =
      ((kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val a : ℂ)⁻¹ * u v x) →
  let t := kpJointFiniteCover C V u
  ∀ (b : Γ → ℂ) (k : Z → ℂ), Continuous k → HasCompactSupport k →
    (∀ a x, k (inl C.datum.cocycle a * x) = (C.ε.val a : ℂ)⁻¹ * k x) →
    (∀ (g : Γ) (y : Y), k (g.val * y.val) = b g * finiteCoverTensor C.datum C.ε.val⁻¹ t y) →
  let I := kpTraceCoverIntegral C.datum C.levels C.proj C.rationalLift hν
  ∃ J : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, (∀ x, J x = c • ((n : ℂ)⁻¹ • I k x)) ∧
  (IsTraceClass (C.jointCoverDiscrete hν J) →
  let W := {v // v ∉ V}
  let G := fun w : W => (τ w.val).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  letI : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  haveI : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  haveI : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology _ (S w)
  ∀ [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)] (m : ∀ w, Measure (G w))
    [∀ w, (m w).IsHaarMeasure] (U : ∀ w, OpenSubgroup (G w))
    (hU : ∀ w, IsCompact (U w : Set (G w)))
    (F : ∀ w, Fin 3 → Hecke.HeckeAlgebra.Corner (m w) (U w) (hU w)),
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
  let L := W × Fin 3 × Bool
  ∀ l : List L,
  let k' := kpTraceInsertWord (X := fun s : L => G s.1) (fun s => m s.1) (fun s => ⇑(j s.1))
    (fun s => ⇑(kpTraceWordTest (m := 1) m U hU F s)) l k
  let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
  let T := kpDiscreteWordOperator (m := 1) (G := G) hν m j hc U hU F l * J
  Tendsto (fun i => C.coveringPeriod (kpTraceNormalizedSplit d α n k') (D i) -
    A.cellRemainder p T (D i)) atTop (𝓝 (operatorTrace (C.jointCoverDiscrete hν T))))

end Langlands.KazhdanPatterson
