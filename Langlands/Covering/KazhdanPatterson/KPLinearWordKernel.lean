import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPProjectedTrace
import Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodKernel

/-! # Ordinary Hecke words as convolution on the norm-one quotient -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K]
  {r : ℕ} {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option quotPrecheck false
local notation "Letter" => W × Fin (r + 2) × Bool
open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "G" v:max => FiniteLocalGL K (r + 1) v
local notation "μ" v:max => sphericalHaar (padicField v) r

private local instance (v : FinitePlace K) : SecondCountableTopology (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r + 1)
private local instance (v : FinitePlace K) : T2Space (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space (r + 1)
private local instance (v : FinitePlace K) : LocallyCompactSpace (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace (r + 1)
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure := sphericalHaar_isHaar (padicField v) r

open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "X" => fun w : Letter => G w.1.val
local notation "ν" => fun w : Letter => μ w.1.val
local notation "b" => fun w : Letter => ⇑(kpTraceLinearLetter w)
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open scoped CompactlySupported _root_.Topology
open Langlands.QuotientIntegration JacquetLanglands ArchimedeanGL RankTwoMoments
open private wordIntegral from Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof
local notation "Y" => AdelicGroupPoints K GLG
local notation "π" => canonicalL2BoundedRightAction hGL
local notation "j" => fun w : Letter => ⇑(kpLinearPlaceMap K r w.1.val)

private theorem placeMap_continuous (w : Letter) : Continuous ((j) w) := by
  have h := (e).symm.continuous.comp (kpTraceLinearCoordinate.continuous (r := r) w.1.val)
  change Continuous (fun x => (e).symm ((e) ((j) w x))) at h
  simpa only [ContinuousMulEquiv.symm_apply_apply] using h

variable (g : SmoothCompactKernel K (r+1))
  (f : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
  (l : List ({v // v ∉ V} × Fin (r+2) × Bool))

/-- Insert the ordinary spherical tests into the adelic kernel in word order,
using the local spherical Haar measures. -/
def kpLinearWordKernel : C_c(Y, ℂ) := by
  have ht := kpLinearRestrictedTest_regular V g f
  have hs := kpTraceInsertWord.test («X» := X) ν placeMap_continuous
    (fun w => (kpTraceLinearLetter w).continuous) (fun w => (kpTraceLinearLetter w).hasCompactSupport)
    ht.1.1 ht.2.1 l
  exact ⟨⟨kpTraceInsertWord («X» := X) ν j b l (kpLinearRestrictedTest V g f), hs.1⟩, hs.2⟩

theorem kpLinearWordKernel.integral (x : H) :
    (kpTraceAmbientWord l ∘L kpLinearRestrictedAction V g f) x =
      ∫ y, kpLinearWordKernel g f l y • π y x ∂Measure.haar := by
  have hx : Continuous fun y => π y x := continuous_canonicalL2RightAction_orbit hGL x
  have hsf : ∀ w : Letter, SigmaFinite ((ν) w) := fun w => by
    have := sphericalHaar_isHaar (padicField w.1.val) r
    have : SecondCountableTopology (G w.1.val) := inferInstance
    have : LocallyCompactSpace (G w.1.val) := inferInstance
    change SigmaFinite (sphericalHaar (padicField w.1.val) r)
    infer_instance
  have ht := kpLinearRestrictedTest_regular V g f
  exact wordIntegral («X» := X) ν j b Measure.haar π x hx placeMap_continuous
    (fun w => (kpTraceLinearLetter w).continuous) (fun w => (kpTraceLinearLetter w).hasCompactSupport)
    ht.1.1 ht.2.1 (kpTraceAmbientLetter (r := r)) (fun w y => kpTraceAmbientLetter.apply w y) l

local notation "R" => kpTraceLinearAction K r
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "τ" => ordinaryPeriodMeasure K r
local notation "U" => kpTraceLinearUnitary K r
local notation "T" => kpTraceAmbientWord l ∘L kpLinearRestrictedAction V g f
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : T2Space N := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology Δ := kpTraceNormOneRational_discrete K (r+1)
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
private local instance : (δ).IsHaarMeasure := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
local notation "c" => kpTraceLinearSplitScale K r α 1
local notation "F" => ordinarySplitAverage α (Nat.succ_ne_zero r) (kpLinearWordKernel g f l)

/-- Integrating out the split centre supplies the exact scalar changing
from adelic Haar measure to product Haar measure. -/
theorem kpLinearWordKernel.split (x : H) :
    ((c) • (T)) x = ∫ y, F y • R y x ∂δ := by
  let D := (e).trans d
  let k := kpLinearWordKernel g f l
  rw [_root_.smul_apply, kpTraceLinearSplitScale, inv_one, one_mul, kpLinearWordKernel.integral]
  refine Eq.trans ?_ (kpTraceSplitAverage_integral D Measure.haar α (δ) k k.continuous
    k.hasCompactSupport _ (kpTraceLinearAction.continuous x)).symm
  rw [NNReal.smul_def, Complex.coe_smul]
  apply congrArg (_ • ·)
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  change k y • π y x = k y • R ((d) ((e) y)).2 x
  rw [kpTraceLinearAction.split, ContinuousMulEquiv.symm_apply_apply]
  rfl

/-- The normalized ambient word is unitarily equivalent to a single
convolution on the rational quotient of the norm-one group. -/
theorem kpLinearWordKernel.convolution :
    isometryConj U ((c) • (T)) = kpQuotientConvolution Δ δ τ ordinaryPeriodMeasure_compatible F := by
  ext1 y
  obtain ⟨x,rfl⟩ := (U).surjective y
  rw [isometryConj_apply, kpLinearWordKernel.split]
  refine Eq.trans ?_ (kpQuotientConvolution.apply Δ δ τ ordinaryPeriodMeasure_compatible F (U x)).symm
  refine ((U).toLinearIsometry.integral_comp_comm _).symm.trans ?_
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  change U (F y • R y x) = _
  rw [map_smul]
  exact congrArg (fun z => F y • z) (kpTraceLinearUnitary.intertwine
    (ordinaryPeriodMeasure_compatible («F» := K) (r := r)).right_invariant y x)

/-- A geometric period minus the contribution outside the specified label
recovers the ordinary word trace with the same Haar conversion. -/
theorem kpLinearRestrictedWordTrace.period_limit [CompactSpace (AdeleQuotient K)] [IsFiniteMeasure τ]
    (u : KPLinearIndex K r → ℝ) (t : ℝ) (p : PeriodCells (LeftQuotient Δ))
    {D : ℝ → Set (LeftQuotient Δ)} (hm : ∀ i, MeasurableSet (D i))
    (hk : ∀ i, IsCompact (D i)) (ho : Tendsto (fun i => τ (D i)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun i => kpLinearNormalization K r * ((∫ x in D i, twistedKernelDiagonal Δ
      (MonoidHom.id (↥N)) (fun _ a => a) F x ∂τ) - ∫ x in D i, p.diagonal («μ» := τ)
      (isometryConj U (((c) • (T)) ∘L (kpLinearLabelSpace u t)ᗮ.starProjection)) x ∂τ))
      atTop (𝓝 ((c) * kpLinearRestrictedWordTrace V g f u t l)) :=
  ((kpLinearRestrictedWordTrace.projected u t V g f l).smul (c)).period_limit
    (Γ := Δ) («μ» := δ) («ν» := τ) (hν := ordinaryPeriodMeasure_compatible) (f := F) U
    (kpLinearWordKernel.convolution g f l α) p hm hk ho

end Langlands.KazhdanPatterson
