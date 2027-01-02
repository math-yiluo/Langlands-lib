import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitJointWord
import Langlands.Covering.KazhdanPatterson.KPJointSignedAbel
import Langlands.Covering.KazhdanPatterson.KPJointLinearTame

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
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
variable (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
open RankTwoMoments Langlands.QuotientIntegration GeneralLinearGroupPoints
open Langlands.Global.AdelicGroupPoints
open _root_.AlgebraicGeometry Filter
open scoped CompactlySupported
variable {𝕜 : Type} [RCLike 𝕜] {p : ArchimedeanPlaceModel K 𝕜} {he : Even n}
    (d : SignedTransferData p C he)
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
variable (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
  (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ)
variable {C V hv α d θ s f u}
namespace SignedWordPair
local notation "N" => AdelicGL.determinantNormOne K 2
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "Letters" => List (W × Fin 3 × Bool)
local notation "Words" => List (W × ℕ × ℤ)
local notation "Pair" => C.SignedWordPair V hv α d θ s f u
local notation "a₀" => signedJointSource p θ s
local notation "f₀" => kpJointFiniteLinear V f
local notation "u₀" => kpJointFiniteCover C V u
variable (Q : C.SignedWordPair V hv α d θ s f u [])

omit [α.IsHaarMeasure] in
include Q in
private theorem initial_regular : Continuous (kpJointFullLinearTest a₀ f₀) ∧
    HasCompactSupport (kpJointFullLinearTest a₀ f₀) := by
  exact (Q.units.full d.T Q.pair.2.1 Q.schwartz Q.pair.1.1 Q.pair.1.2.1).1

/-- Extend the ordinary test of the initial pair to arbitrary lists of letters. -/
def sphericalTest (l : Letters) : C_c(↥N, ℂ) :=
  splitJointTest α (show kpJointFiniteData C f₀ u₀ from Q.pair.2.1)
    Q.initial_regular.1 Q.initial_regular.2 l

theorem sphericalTest_word : SplitSphericalWord (fun w : W => w.val) Q.sphericalTest := by
  unfold sphericalTest
  apply splitJointTest_word
  intro w
  exact dite_eq_right w.property

include Q in
theorem sphericalTest_eq {l : Words} (P : Pair l) : Q.sphericalTest (tameLetters l) = P.linear := by
  apply DFunLike.coe_injective
  exact (splitJointTest_eq α (show kpJointFiniteData C f₀ u₀ from Q.pair.2.1)
    Q.initial_regular.1 Q.initial_regular.2 (tameLetters l)).trans P.pair.2.2.1.symm

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
private local instance : T2Space N := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : LocallyCompactSpace (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.1
private local instance : T2Space (AdelicGL K 2) := (kpTrace_adelic_topology K 2).1
private local instance : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace N := (kpTrace_adelic_topology K 2).2.2.2
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : CompactSpace (↥(jordanCompact K)) :=
  isCompact_iff_compactSpace.mp (isCompact_jordanCompact K)
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
variable (μA : Measure (Adeles K)) [μA.IsAddHaarMeasure]
    (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]
local notation "Z" => ordinaryDiagonal K
local notation "Λ" => Subgroup.subgroupOf (adelicDeterminantNormOneRational K 2) Z
private local instance : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun z : N => z ∈ Z)).t2Space
private local instance : LocallyCompactSpace (Z) := (isClosed_splitTorus K).locallyCompactSpace
private local instance : SecondCountableTopology (Z) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (Z) := inferInstanceAs (BorelSpace {z : N // z ∈ Z})
variable {μZ : Measure (↥(ordinaryDiagonal K))} [IsLocallyFiniteMeasure μZ]
    {ν : Measure (LeftQuotient ((adelicDeterminantNormOneRational K 2).subgroupOf (ordinaryDiagonal K)))}

/-- Initial correlation membership suffices for the unweighted signed Abel periods. -/
theorem lineTrace_abelPeriod_of_span (P : ∀ l : Words, Pair l)
    (hν : IsCompatible Λ μZ Measure.count ν)
    (h0 : splitNormalize K (splitAbelTest K μA μK (P []).linear) ∈ splitCorrelationSpan μZ) :
    LineTrace (fun l => jointMomentScale V l * (P l).abelPeriod μA μK) := by
  have he (l : Words) := (P []).sphericalTest_eq (P l)
  rw [← he []] at h0
  have ht := (P []).sphericalTest_word.lineTrace μA μK hν h0
  convert ht using 1
  funext l
  rw [splitWordPeriod,he,← ordinaryWordScale_eq]
  rfl

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
