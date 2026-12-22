import Langlands.Covering.KazhdanPatterson.KPJointSignedPeriods
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanPeriods

/-! # Matched compact tests for the signed geometric discrepancy -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 300000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
open NumberField hiding FinitePlace InfinitePlace
open BaseChange Correspondence Unramified HarmonicAnalysis.Distribution
open private outside_word_match from Langlands.Covering.KazhdanPatterson.KPJointStandardWord
section Tame
variable
  {V : Finset (Global.FinitePlace K)}
  (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
local notation "W" => {v // v ∉ V}
local notation "Fv" => fun v : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => fun v => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "G" => fun w : W => ((σ) w.val).Extension
local notation "S" => fun w : W => C.tameSplit w.val (hv w)
local notation "L" => fun v : Global.FinitePlace K => GeneralLinear 2 ((Fv) v)
local notation "U" => fun w : W => kpLiftOpenSubgroup ((σ) w.val) ((S) w)
local notation "hU" => fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
local notation "J" => fun w : W => ⇑(C.traceLocalEquiv w.val)
local notation "ϖ" => fun w : W => (LocalFieldData.ofInstances ((Fv) w.val)).uniformizerUnit
variable (l : List ({v // v ∉ V} × Fin 3 × Bool))

/-- For finite functions extended by units, matching of the extensions already
suffices to insert the entire tame word. -/
theorem jointTameTest_matching
    (f : ∀ v : V, (L) v.val → ℂ) (u : ∀ v : V, ((σ) v.val).Extension → ℂ)
    (h₀ : kpJointFiniteData C (kpJointFiniteLinear V f) (kpJointFiniteCover C V u)) :
    kpJointFiniteData C (kpJointWordLinear l (kpJointFiniteLinear V f))
      (C.jointTameTest hv l (kpJointFiniteCover C V u)) := by
  let ν := C.jointTameHaar hv
  have hν := C.jointTameHaar_isHaar hv
  let t : ∀ w, TopologicalSpace ((G) w) := fun w => ((S) w).topology
  let tg : ∀ w, IsTopologicalGroup ((G) w) := fun w => ((S) w).isTopologicalGroup
  let t₂ : ∀ w, T2Space ((G) w) := fun w => by
    have := LocalFieldTopology.generalLinear_t2Space ((Fv) w.val) 2
    exact ((S) w).t2Space
  let m : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  let b : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  let h : ∀ w, (ν w).IsHaarMeasure := hν
  let F := fun w : W => kpCoverStandardTest ((σ) w.val) (ν w) ((U) w) ((hU) w) ((ϖ) w)
  refine kpJointFiniteData.word («G» := G) ν U hU F J l h₀ ?_
  intro w
  rw [kpJointFiniteLinear, dite_eq_right w.property, kpJointFiniteCover, dite_eq_right w.property]
  exact outside_word_match C hv ν hν kpSphericalOrbitalTransfer w
end Tame

variable (V : Finset (FinitePlace K))
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.OperatorIdeals Correspondence Unramified JacquetLanglands
open scoped NNReal
open HarmonicAnalysis.Distribution
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj (by decide)
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
open RankTwoMoments Langlands.QuotientIntegration GeneralLinearGroupPoints
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CompactlySupported
local notation "Δ" => adelicDeterminantNormOneRational K (1+1)
local notation "Y" => LeftQuotient Δ
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
variable {𝕜 : Type} [RCLike 𝕜] {p : ArchimedeanPlaceModel K 𝕜} {he : Even n}
    (d : SignedTransferData p C he)
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
local notation "a₀" => signedJointSource p θ s
local notation "N" => AdelicGL.determinantNormOne K 2
variable (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
  (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ)
  (l : List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ))
local notation "fl" => kpJointWordLinear (tameLetters l) (kpJointFiniteLinear V f)
local notation "ul" => C.jointTameTest hv (tameLetters l) (kpJointFiniteCover C V u)

/-- The two compact tests at one word, including their common source and the
finite regularity used in the orbit formulas. -/
structure SignedWordPair where
  linear : C_c(↥N, ℂ)
  cover : C_c(M, ℂ)
  pair : kpJointSplitPair α d.T a₀ fl ul linear cover
  schwartz : kpJointFiniteSchwartz C fl ul
  units : kpJointFiniteUnits C fl ul

private local instance : T2Space N := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace N := (kpTrace_adelic_topology K 2).2.2.2
local notation "e₀" => kpTraceCoverSplit D C.levels C.proj (by decide : (2 : ℕ) ≠ 0)
  (fun b => Subtype.ext b.property)

theorem nonempty_signedWordPair (ht : ∀ v, MatchesSplitScalar (d.T v))
    (hm : kpJointFiniteData C (kpJointFiniteLinear V f) (kpJointFiniteCover C V u))
    (hs : kpJointFiniteSchwartz C (kpJointFiniteLinear V f) (kpJointFiniteCover C V u)) :
    Nonempty (C.SignedWordPair V hv α d θ s f u l) := by
  have hw := C.jointTameTest_matching hv (tameLetters l) f u hm
  have hsw := jointStandardWord.schwartz C hv (C.jointTameHaar hv) (C.jointTameHaar_isHaar hv)
    (tameLetters l) hs
  have huw := C.jointTameTest_units hv (tameLetters l) (kpJointFiniteUnits.selected C V f u)
  have ha := signedJointSource_spherical p θ s
  obtain ⟨⟨hf,hF⟩,hu,hU⟩ := huw.full d.T hw hsw ha.1 ha.2.1
  have hl := kpTraceNormalizedSplit_test (kpTraceNormSplit (by decide : (2 : ℕ) ≠ 0)).symm α 1 hf hF
  have hc := kpTraceNormalizedSplit_test e₀ α (n : ℂ) hu hU
  exact ⟨⟨⟨_,hl.1⟩,hl.2⟩,⟨⟨_,hc.1⟩,hc.2⟩,hw.splitPair α ha ht,hsw,huw⟩

variable {C V hv α d θ s f u l} in
omit [α.IsHaarMeasure] in
/-- Exact decomposition on each cutoff, with the normalization of the word
outside both the semisimple and Jordan differences. -/
theorem SignedWordPair.period_eq (P : C.SignedWordPair V hv α d θ s f u l)
    (B : ℝ → Set Y) (R : ℝ) :
    C.signedPeriodDifference V hv α d θ s B f u R l = jointMomentScale V l *
      (periodDifferenceWithoutJordan C P.linear P.cover (B R) +
        (ordinaryJordanPeriod P.linear (B R) - n * coverJordanPeriod C P.cover (B R))) := by
  rw [periodDifferenceWithoutJordan, sub_add_cancel]
  unfold signedPeriodDifference signedOrdinaryPeriod signedCoverTest ordinaryDiagonalPeriod
  rw [P.pair.2.2.1, P.pair.2.2.2]

end Langlands.KazhdanPatterson.KPTraceCoverData
