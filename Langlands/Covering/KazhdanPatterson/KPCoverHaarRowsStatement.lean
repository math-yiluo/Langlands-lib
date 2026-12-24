import Langlands.Covering.KazhdanPatterson.KPJointCoverLines
import Langlands.Covering.KazhdanPatterson.KPCellWeylBalanceStatement

/-! # Outside Haar measures and the continuous covering cells -/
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

/-- All ordered products of the outside operators are independent of the
chosen Haar measures. Initial continuous data for one full kernel then give
scaled line rows for the complementary cells for every choice of measures. -/
def KPCoverHaarRowsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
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
    (D : ℝ → Set (LeftQuotient Δ)), (∀ i, MeasurableSet (D i)) →
    Tendsto (fun i => ordinaryPeriodMeasure K 1 (D i)ᶜ) atTop (𝓝 0) →
  haveI := hβ.1
  haveI : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).1
  haveI : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).2
  haveI := d.symm.isHaarMeasure_map (α.prod β)
  let c := (haarScalarFactor ((α.prod β).map d.symm) (coverHaarMeasure cov) : ℝ)
  ∀ (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
  let τ := fun v : FinitePlace K => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
  let Fv := fun v : FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion
  let W := {v // v ∉ V}
  let G := fun w : W => (τ w.val).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  let tG : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  let t₂ : ∀ w, T2Space (G w) := fun w => by
    have := LocalFieldTopology.generalLinear_t2Space (Fv w.val) 2
    exact (S w).t2Space
  let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
  let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
  let sc : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology _ (S w)
  let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
  ∀ (μw : ∀ w, Measure (G w)) [hμw : ∀ w, (μw w).IsHaarMeasure],
  let ϖ := fun w : W => (LocalFieldData.ofInstances (Fv w.val)).uniformizerUnit
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
  let U := fun w : W => kpLiftOpenSubgroup (τ w.val) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let T := fun w : W => kpCoverStandardTest (τ w.val) (μw w) (U w) (hU w) (ϖ w)
  let L := W × Fin 3 × Bool
  let Tμ := kpDiscreteWordOperator (m := 1) (G := G) hν μw j hc U hU T
  (∀ l : List L, Tμ l = C.jointTameOperator hν hv l) ∧
  ∀ (k : Z → ℂ), Continuous k → HasCompactSupport k →
    (∀ a x, k (inl C.datum.cocycle a * x) = (C.ε.val a : ℂ)⁻¹ * k x) →
  let J₀ := kpTraceCoverIntegral C.datum C.levels C.proj C.rationalLift hν
  ∀ (J : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν), (∀ x, J x = c • ((n : ℂ)⁻¹ • J₀ k x)) →
  ∀ (I : Type) [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (F : A.ContinuousLineData (I := I) hv J D),
    KPCellLineRows F.param F.c (fun r l => jointMomentScale V l *
      A.cellRemainder p (Tμ (tameLetters l) * J) (D r))

end Langlands.KazhdanPatterson
