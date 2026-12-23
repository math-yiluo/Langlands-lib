import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularWordPeriodSingleAverageStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordCellStatement
import Langlands.Covering.KazhdanPatterson.KPJointCoverInitial

/-! # Regular mixed moments with complementary cell integrals -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial RankTwoMoments Filter
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open _root_.AlgebraicGeometry
open scoped Classical _root_.Topology CompactlySupported CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local irreducible] family

open GlobalClassFieldTheory.Reciprocity IsDedekindDomain HarmonicAnalysis KPTraceCoverData
open NumberField hiding FinitePlace InfinitePlace
open NormalizedTwoCocycle.Extension (inl)
open Langlands.Global.ArchimedeanGL
open scoped NNReal
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

open Langlands.Automorphic Langlands.Analysis Langlands.Analysis.OperatorIdeals
open DiscreteHeckeIsolation GeneralLinearLocalChart Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance (K : Type) [Field K] [NumberField K] (v : Global.FinitePlace K) :
    TotallyDisconnectedSpace (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 v

/-- The affine comparison with both discrete traces exposed. The remaining
integrals use only the complementary projections on their respective sides. -/
def KPRankTwoRegularCellBalanceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let G₀ := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
  haveI : IsAffine G₀.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
  haveI : Smooth G₀.X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
  let H := AdelicGL.determinantNormOne K 2
  haveI : T2Space (↥H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
  let Δ := adelicDeterminantNormOneRational K 2
  let Y₀ := LeftQuotient Δ
  let ν₀ := ordinaryPeriodMeasure K 1
  haveI : IsFiniteMeasure ν₀ := finite_ordinaryPeriodMeasure K
  let Z := C.datum.cocycle.Extension
  let X := Z ⧸ kpSplitCentreLift C.datum
  let Y := LeftQuotient (kpSplitCentreRationalSubgroup C.datum C.rationalLift)
  ∀ [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)] [SecondCountableTopology (AdelicGL K 2)]
    [LocallyCompactSpace (↥H)] [SecondCountableTopology (↥H)] [MeasurableSpace (↥H)] [BorelSpace (↥H)]
    (P : Subgroup (AdelicGroupPoints K G₀))
    (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
    (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
    (hmax : IsMaximalCompactSubgroup K G₀ P),
  let μN := Measure.map (normOneAdelicHomeomorph K 2) (Measure.haar : Measure (normOneSubgroup K G₀))
  haveI := (kpTraceLinearUnitary.haar (K := K) (r := 1)).1
  ∀ (m : CommonCentralizerMeasures Δ (ordinaryDiagonal K) μN) (y : AdelicGroupPoints K G₀)
    [MeasurableSpace X] [BorelSpace X] (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (β : Measure X)
    (hβ : C.ProjectionMeasure μN β) (R : C.CoverPeriodModel hν β) [IsFiniteMeasure R.volume]
    (p₀ : PeriodCells Y₀) (p₁ : PeriodCells Y),
  let Γ := kpPureArchimedeanSubgroup C.datum
  let hr := (by decide : (2 : ℕ) ≠ 0)
  let d := kpTraceCoverSplit C.datum C.levels C.proj hr (fun b => Subtype.ext b.property)
  haveI : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K 2).X.hom := by
    have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin 2)).smooth
    infer_instance
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  letI : MeasurableSpace Z := borel _
  haveI : BorelSpace Z := ⟨rfl⟩
  haveI : LocallyCompactSpace Z := cov.locallyCompactSpace
  haveI : T2Space Z := cov.t2Space
  haveI : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov
  haveI := hβ.1
  haveI : SecondCountableTopology X := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).1
  haveI : LocallyCompactSpace X := (kpSplitCentreQuotient_countable_lc C.datum C.levels C.proj).2
  haveI := d.symm.isHaarMeasure_map (α.prod β)
  let c₁ := (haarScalarFactor ((α.prod β).map d.symm) (coverHaarMeasure cov) : ℝ)
  let c₀ := kpTraceLinearSplitScale K 1 α 1
  let P₀ := discreteSpectrum K G₀ (isConnectedReductive_generalLinear K (Fin 2))
  let U₀ := kpTraceLinearUnitary K 1
  0 < c₁ ∧
  ∀ (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
  let τ := fun v : FinitePlace K => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
  let Fv := fun v : FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion
  ∀ (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion))
    (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ),
    KPSelectedStarMatch C V (fun v => f v) u →
  let t := kpJointFiniteCover C V u
  ∀ (b : Γ → ℂ) (k : C.datum.cocycle.Extension → ℂ), Continuous k → HasCompactSupport k →
    (∀ a x, k (inl C.datum.cocycle a * x) = (C.ε.val a : ℂ)⁻¹ * k x) →
    (∀ (g : Γ) (y : kpFiniteAdelicCover C.datum), k (g.val * y.val) = b g * finiteCoverTensor C.datum C.ε.val⁻¹ t y) →
    (∀ x ∈ tsupport b, ∀ v, IsRegularSemisimple
      (infiniteCoordinates K 2 (kpPureArchimedeanProjection C.datum x) v)) →
  ∀ g : SmoothCompactKernel K 2, g.val.val = kpArchRegularPullback C b →
  let B₀ := kpLinearRestrictedAction V g (kpLinearCompletionTests (r := 1) kpTraceCompletion
    kpTraceCompletion.continuous V f)
  let I := kpTraceCoverIntegral C.datum C.levels C.proj C.rationalLift hν
  ∃ B₁ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, (∀ x, B₁ x = c₁ • ((n : ℂ)⁻¹ • I k x)) ∧
  (IsTraceClass (ordinaryDiscrete (K := K) B₀) → IsTraceClass (C.jointCoverDiscrete hν B₁) →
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
  let J := splitQuotientCutoff K hK hρ y
  let f₀ := kpJointFiniteLinear V (fun v => f v)
  ∀ l : List (W × ℕ × ℤ),
  let w := tameLetters l
  let k' := kpTraceInsertWord (X := fun s : L => G s.1) (fun s => μw s.1) (fun s => ⇑(j s.1))
    (fun s => ⇑(kpTraceWordTest (m := 1) μw U hU T s)) w k
  let f' := kpJointWordLinear w f₀
  let u' := C.jointStandardWord hv μw hμw w t
  let a := kpArchRegularPullback C b ∘ (jointCoordinates K).symm
  let A := kpJointSplitSource α a
  let M := jointMomentScale V l
  let T₀ := (M⁻¹ * c₀) • (ordinaryWordOperator (K := K) V l * B₀)
  let Q₀ := isometryConj U₀ (T₀ * P₀ᗮ.starProjection)
  let T₁ := kpDiscreteWordOperator (m := 1) (G := G) hν μw j hc U hU T w * B₁
  let L₀ := fun r => ∫ x in J r, @PeriodCells.diagonal Y₀ _ _ p₀ ν₀ _ Q₀ x ∂ν₀
  let L₁ := fun r => R.cellRemainder p₁ T₁ (J r)
  let d₀ := ordinaryJointDiscrete V B₀ l
  let d₁ := operatorTrace (C.jointCoverDiscrete hν T₁)
  ∃ (F : C_c(↥H, ℂ)) (U' : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ))
    (B : ℂ), ⇑F = kpJointLinearTest A f' ∧ ⇑U' = kpTraceNormalizedSplit d α (n : ℂ) k' ∧
    KPRegularOrbitBalance C A f' u' F U' ∧
  let c := (splitDegreeFactor K m.rational : ℂ) / (2 * n)
  let L := splitPairsOver (ordinaryClasses K F)
  let D := splitPeriodPairs C F U'
  let δ := diagonalMatrixUnits (n := Fin 2) K
  let hx := fun s : D => (regular_splitPower_iff n s.val).mpr ((mem_splitPeriodPairs C F U' s.val).mp s.property).1
  let η₀ := fun s => (splitDiagonalMeasures K m s).orbital
  let p := ∑ s ∈ L, splitOrbitIntegral K m.orbital F s
  (∀ᶠ S : Finset (FinitePlace K) in atTop,
    let q := ∑ s ∈ L, ∑ i : NumberField.InfinitePlace K ⊕ S,
      placeSplitOrbitIntegral K hK hρ hmax y m.orbital F (kpJointPlaces S i).swap s
    let t := ∑ s : D, ∑ v : S, orbitWeightDifference C (δ s.val.val) (hx s) (η₀ s.val) F U'
      (linearOrbitWeight K hK hρ hmax y (.inl v.val) s.val)
    B = M * (-c * (((n : ℂ) - 1) * q + t))) ∧
  Tendsto (fun r : ℝ => M * L₀ r - (M * n) * L₁ r -
    (r : ℂ) * (M * (c * (2 * ((n : ℂ) - 1) * p)))) atTop (𝓝 (B - (c₀ * d₀ - (M * n) * d₁))))

end Langlands.KazhdanPatterson
