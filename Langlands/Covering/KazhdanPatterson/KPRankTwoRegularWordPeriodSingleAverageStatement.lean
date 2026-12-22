import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularWordOrbitStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoSemisimpleAsymptotic
import Langlands.Covering.KazhdanPatterson.KPJointOrdinaryAsymptotic
import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordConvolutionStatement

/-! # Truncated periods for mixed words on the regular locus -/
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

/-- Affine asymptotics of the scaled joint periods for each mixed Hecke word.
The constant stabilizes over finite sets of places and the same split averages
satisfy the orbital product formulas. -/
def KPRankTwoRegularWordPeriodSingleAverageStatement : Prop :=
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
  ∀ [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)] [SecondCountableTopology (AdelicGL K 2)]
    [LocallyCompactSpace (↥H)] [SecondCountableTopology (↥H)] [MeasurableSpace (↥H)] [BorelSpace (↥H)]
    (P : Subgroup (AdelicGroupPoints K G₀))
    (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
    (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
    (hmax : IsMaximalCompactSubgroup K G₀ P)
    (μN : Measure (↥H)) [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    (m : CommonCentralizerMeasures Δ (ordinaryDiagonal K) μN) (y : AdelicGroupPoints K G₀),
    IsCompatible Δ μN Measure.count (ordinaryPeriodMeasure K 1) →
  let Γ := kpPureArchimedeanSubgroup C.datum
  let hr := (by decide : (2 : ℕ) ≠ 0)
  let d := kpTraceCoverSplit C.datum C.levels C.proj hr (fun b => Subtype.ext b.property)
  ∀ (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (V : Finset (FinitePlace K))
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
  ∀ (μw : ∀ w, Measure (G w)) [hμw : ∀ w, (μw w).IsHaarMeasure],
  let ϖ := fun w : W => (LocalFieldData.ofInstances (Fv w.val)).uniformizerUnit
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
  let U := fun w : W => kpLiftOpenSubgroup (τ w.val) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let T := fun w : W => kpCoverStandardTest (τ w.val) (μw w) (U w) (hU w) (ϖ w)
  let L := W × Fin 3 × Bool
  let J := splitQuotientCutoff K hK hρ y
  let f₀ := kpJointFiniteLinear V (fun v => f v)
  ∀ (z : ℂ) (l : List (W × ℕ × ℤ)),
  let w := tameLetters l
  let k' := kpTraceInsertWord (X := fun s : L => G s.1) (fun s => μw s.1) (fun s => ⇑(j s.1))
    (fun s => ⇑(kpTraceWordTest (m := 1) μw U hU T s)) w k
  let f' := kpJointWordLinear w f₀
  let u' := C.jointStandardWord hv μw hμw w t
  let a := kpArchRegularPullback C b ∘ (jointCoordinates K).symm
  let A := kpJointSplitSource α a
  let M := jointMomentScale V l * z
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
  Tendsto (fun r : ℝ => ordinaryJointPeriod α V J a f₀ z r l - (M * n) * C.coveringPeriod U' (J r) -
    (r : ℂ) * (M * (c * (2 * ((n : ℂ) - 1) * p)))) atTop (𝓝 B)

end Langlands.KazhdanPatterson
