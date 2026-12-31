import Langlands.Covering.KazhdanPatterson.KPJointSignedAbel
import Langlands.Covering.KazhdanPatterson.KPJointSplitPowerProper

/-! # Matching the signed Abel periods on rational diagonals -/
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
local notation "δ" => Langlands.GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin 2) K
local notation "R" => rationalDiagonal K
local notation "T₁" => splitCoverAbelTest C μA μK P.cover (fun _ _ => 1) continuous_const
local notation "T₀" => splitAbelTest K μA μK P.linear

/-- Period of the covering Abel transform on the torus of diagonal roots. -/
def coverAbelPeriod : ℂ := splitPeriodization K T₁ (π 1)

open private integral_prod_zero_of_slices from Langlands.Covering.KazhdanPatterson.KPJointSignedAbel

variable [IsLocallyFiniteMeasure α]
    (σ : Measure (InfiniteCompletion K p.place)) [σ.IsAddHaarMeasure]
    (h : let t := s.tests K (factors p)
         placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
    (ht : ∀ v, MatchesSplitScalar (d.T v))
    (hd : HasRadialModel (d.T p.place)) (hu : d.D.HasUnitaryTriangles)

include ht in
theorem splitPower_integral_eq (t : RegularSplitPair K) (hi : Function.Injective (t.val ^ n)) :
    splitOrbitIntegral K m.orbital P.linear t =
      splitOrbitIntegral K m.orbital (splitPowerTest C P.cover t) t := by
  have hx := (regular_splitPower_iff n t).mpr hi
  obtain ⟨S,hS⟩ := splitPowerComparison_of_pair α P.pair ht (δ t.val) hx
  obtain ⟨e⟩ := nonempty_orbitEvaluationData S (kpRegular_of_regular_pow hx) (splitDiagonalMeasures K m t)
  rw [← splitDiagonalMeasures_integral K m t P.linear,
    ← splitDiagonalMeasures_integral K m t (splitPowerTest C P.cover t), splitPowerTest, dite_eq_left hi]
  exact SplitPowerComparison.integral_eq α (hS S le_rfl) e

include σ h hd hu in
theorem coverAbel_collision (t : Fin 2 → Kˣ) (hi : ¬Function.Injective (t ^ n)) :
    T₁ (R t) = 0 := by
  have hc : t ^ n = fun _ => t 0 ^ n := by
    funext i
    fin_cases i
    · rfl
    by_contra hn
    apply hi
    intro j k hjk
    fin_cases j <;> fin_cases k
    · rfl
    · exact (hn hjk.symm).elim
    · exact (hn hjk).elim
    · rfl
  have he : (fun x => (1 : ℂ) * splitCoverAbelKernel C P.cover (R t) x) =
      coverJordanAdeleTest C P.cover (t 0 ^ n) := by
    funext x
    rw [one_mul, splitCoverAbelKernel_scalar C P.cover hc]
    rfl
  have hi' := integrable_splitCoverAbelKernel C μA μK P.cover (R t) (continuous_const (y := (1 : ℂ)))
  change (∫ x, (1 : ℂ) * splitCoverAbelKernel C P.cover (R t) x ∂μA.prod μK) = 0
  rw [he] at hi' ⊢
  have : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  exact integral_prod_zero_of_slices hi' (integral_eq_zero_of_jordanArchCancellation K p.place μA σ
    (P.cover_jordanCancellation σ h hd hu (t 0 ^ n)
      ⟨infiniteIdeleProjection K p.place (diagonalUnits K (t 0)),by rw [map_pow,map_pow]⟩))

include m σ h ht hd hu

theorem signedAbel_regular (t : RegularSplitPair K) : T₁ (R t.val) = T₀ (R t.val) := by
  obtain ⟨c,hc,he⟩ := splitOrbital_eq_both_abel C m μA μK
  obtain ⟨hf,hg⟩ := he t (fun _ => 1) continuous_const
  have h0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hl : splitOrbitIntegral K m.orbital P.linear t = (c : ℂ) * T₀ (R t.val) := by
    change _ = (c : ℂ) * splitAbelTransform K μA μK P.linear (fun _ _ => 1) (R t.val)
    simpa only [splitOrbitIntegral,splitAbelTransform,one_mul] using hf P.linear
  apply mul_left_cancel₀ h0
  rw [← hl]
  by_cases hi : Function.Injective (t.val ^ n)
  · rw [P.splitPower_integral_eq m ht t hi]
    change (c : ℂ) * (∫ x, (1 : ℂ) * splitCoverAbelKernel C P.cover (R t.val) x ∂μA.prod μK) = _
    simpa only [splitOrbitIntegral,one_mul] using (hg P.cover hi).symm
  · rw [P.coverAbel_collision μA μK σ h hd hu t.val hi, mul_zero,
      ← splitDiagonalMeasures_integral K m t P.linear]
    exact (orbitVanishesAway_split_collision p θ s α h ht P.pair.2.1 P.pair.2.2.1 m t hi).ordinary.symm

theorem coverAbelPeriod_eq : P.coverAbelPeriod μA μK = P.abelPeriod μA μK := by
  rw [coverAbelPeriod,abelPeriod,splitPeriodization_one,splitPeriodization_one]
  congr 1
  · exact tsum_congr (P.signedAbel_regular m μA μK σ h ht hd hu)
  apply tsum_congr
  intro a
  rw [splitAbelTest_scalar, P.linear_jordan_zero μA μK σ h]
  exact P.coverAbel_collision μA μK σ h hd hu _ fun hi => (by decide : (0 : Fin 2) ≠ 1) (hi rfl)

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
