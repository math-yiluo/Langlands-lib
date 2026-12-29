import Langlands.Covering.KazhdanPatterson.KPJointJordanCover
import Langlands.Covering.KazhdanPatterson.KPJointAbelSum
import Langlands.Covering.KazhdanPatterson.KPJointSignedSupport
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanAdditiveZero

/-! # The signed split slope as a torus period -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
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
variable (α : Measure ℝ≥0ˣ)
open RankTwoMoments Langlands.QuotientIntegration GeneralLinearGroupPoints
open Langlands.Global.AdelicGroupPoints
open _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CompactlySupported
variable {𝕜 : Type} [RCLike 𝕜] {p : ArchimedeanPlaceModel K 𝕜} {he : Even n}
    (d : SignedTransferData p C he)
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
local notation "N" => AdelicGL.determinantNormOne K 2
variable (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
  (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ)
  (l : List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ))
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable {C V hv α d θ s f u l}
namespace SignedWordPair
variable (P : C.SignedWordPair V hv α d θ s f u l)
private local instance : T2Space N := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : LocallyCompactSpace (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.1
private local instance : T2Space (AdelicGL K 2) := (kpTrace_adelic_topology K 2).1
private local instance : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace N := (kpTrace_adelic_topology K 2).2.2.2
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
private local instance : MeasurableSpace (InfiniteCompletion K p.place) := borel _
private local instance : BorelSpace (InfiniteCompletion K p.place) := ⟨rfl⟩
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : CompactSpace (↥(jordanCompact K)) :=
  isCompact_iff_compactSpace.mp (isCompact_jordanCompact K)
variable (μA : Measure (Adeles K)) [μA.IsAddHaarMeasure]
    (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]
local notation "Λ" => Subgroup.subgroupOf (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K)
local notation "π" => leftQuotientMap Λ
local notation "c₀" => (splitDegreeFactor K m.rational : ℂ)

/-- Period of the ordinary Abel transform at the identity class of the diagonal torus. -/
def abelPeriod : ℂ := splitPeriodization K (splitAbelTest K μA μK P.linear) (π 1)

private theorem integral_prod_zero_of_slices {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure X} {ν : Measure Y} [SFinite ρ] [IsFiniteMeasure ν]
    {g : X × Y → ℂ} (hi : Integrable g (ρ.prod ν))
    (hz : ∀ k, Integrable (fun x => g (x,k)) ρ → (∫ x, g (x,k) ∂ρ) = 0) :
    (∫ x, g x ∂ρ.prod ν) = 0 := by
  rw [integral_prod_symm _ hi]
  exact (integral_congr_ae (hi.prod_left_ae.mono fun k hk => hz k hk)).trans (integral_zero _ _)

variable [IsLocallyFiniteMeasure α]
    (σ : Measure (InfiniteCompletion K p.place)) [σ.IsAddHaarMeasure]
    (h : let t := s.tests K (factors p)
         placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
include h

omit [MeasurableSpace (N)] [BorelSpace (N)] in
theorem linear_jordanCancellation (a : Kˣ) :
    JordanArchCancellation K p.place σ (ordinaryJordanAdeleTest K P.linear a) := by
  rw [P.pair.2.2.1]
  exact signed_linear_jordanCancellation p α σ θ s h _ a

omit [MeasurableSpace (N)] [BorelSpace (N)] in
theorem cover_jordanCancellation (hd : HasRadialModel (d.T p.place)) (hu : d.D.HasUnitaryTriangles)
    (a : Kˣ) (ha : ∃ v : (InfiniteCompletion K p.place)ˣ,
      v ^ n = infiniteIdeleProjection K p.place (diagonalUnits K a)) :
    JordanArchCancellation K p.place σ (coverJordanAdeleTest C P.cover a) := by
  obtain ⟨v,hv⟩ := ha
  rw [P.pair.2.2.2]
  exact signed_cover_jordanCancellation p d α σ θ s hd hu P.pair.2.1 h hv

include σ in
theorem linear_jordan_zero (a : Kˣ) :
    (∫ x, ordinaryJordanAdeleTest K P.linear a x ∂μA.prod μK) = 0 := by
  have hi : Integrable (ordinaryJordanAdeleTest K P.linear a) (μA.prod μK) := by
    simpa only [one_mul,splitAbelKernel_scalar] using
      integrable_splitAbelKernel K μA μK P.linear (rationalDiagonal K (fun _ => a))
        (continuous_const (y := (1 : ℂ)))
  have : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  exact integral_prod_zero_of_slices hi
    (integral_eq_zero_of_jordanArchCancellation K p.place μA σ (P.linear_jordanCancellation σ h a))

include σ in
theorem splitSlope_abel (ht : ∀ v, MatchesSplitScalar (d.T v)) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (l : List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ))
        (Q : C.SignedWordPair V hv α d θ s f u l),
      Q.splitSlope m = c₀ / (2 * n) * (2 * (((n : ℂ) - 1) * ((c : ℂ) * Q.abelPeriod μA μK))) := by
  obtain ⟨c,hc,hc'⟩ := splitOrbitSum_eq_abel K m μA μK
  refine ⟨c,hc,fun l Q => ?_⟩
  rw [Q.splitSlope_eq m h ht,hc']
  simp only [Q.linear_jordan_zero μA μK σ h,tsum_zero,sub_zero,abelPeriod]

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
