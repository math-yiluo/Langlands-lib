import Langlands.Covering.KazhdanPatterson.KPTraceLinearDistribution
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # The ordinary Haar measure on an adelic box -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open Langlands.Correspondence CompletionPadic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

open OperatorDeterminantSlice
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

attribute [local instance] kpLinearFactorsCuspidalComplete
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open GeneralLinearGroupPoints PositiveRealTorus kpTraceCentreCoordinates
open private exactFactors from Langlands.Covering.KazhdanPatterson.KPLinearFactors
open scoped ENNReal

set_option hygiene false in
local notation "A" => AdelicGroupPoints K GLG
set_option hygiene false in
local notation "e" => adelicHomeomorph K (r+1)
local notation "e∞" => infiniteHomeomorph K (r+1)
set_option hygiene false in
local notation "G" => InfiniteAdelicGL K (r+1)
set_option hygiene false in
local notation "mArch" => ArchimedeanGL.leftHaarMeasure K (r+1)
local notation "λ₀" => kpLinearCompletionHaar kpTraceCompletion kpTraceCompletion.continuous r
local notation "I" => fun v : Global.FinitePlace K => GeneralLinearGroup.integralSubgroup (Fin (r+1))
  (kpNumberFieldIntegralRings (K := K) (Sum.inl v))

private local instance : MeasurableSpace G := ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace G := ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)

/-- The finite integral box with prescribed archimedean part, in matrix coordinates. -/
def kpTraceLinearBox {s : ℕ} (W : Set (InfiniteAdelicGL K s)) : Set (AdelicGL K s) :=
  {x | AdelicGL.infinite K s x ∈ W ∧ ∀ v : Global.FinitePlace K,
    kpAdelicGLEval s (.inl v) x ∈ GeneralLinearGroup.integralSubgroup (Fin s)
      (kpNumberFieldIntegralRings (K := K) (Sum.inl v))}

/-- The ordinary normalization is determined by the volume of any positive
finite archimedean window with integral finite conditions. -/
def KPTraceLinearBoxStatement (K : Type) [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] (r : ℕ) : Prop :=
  ∀ (_ : KPLinearIndex K r) (W : Set G), MeasurableSet W → (mArch) W ≠ 0 → (mArch) W ≠ ⊤ →
    MeasurableSet ((e) ⁻¹' kpTraceLinearBox W) ∧
    (Measure.haar : Measure A) ((e) ⁻¹' kpTraceLinearBox W) =
      ENNReal.ofReal (kpLinearFactors_commonScale K r).choose * (mArch) W

theorem kpTraceLinearBoxVolume : KPTraceLinearBoxStatement K r := by
  intro S W hw h0 ht
  let B := (e∞) ⁻¹' W
  have hb : MeasurableSet B := (e∞).continuous.measurable hw
  have hB : archimedeanChartHaar e∞ B = (mArch) W :=
    (measurePreserving_archimedeanChart e∞).measure_preimage hw.nullMeasurableSet
  have he : (e) ⁻¹' kpTraceLinearBox W = {x : A | AdelicGroupPoints.infinite K GLG x ∈ B ∧
      ∀ v : Global.FinitePlace K, atPlace K GLG (.inr v) x ∈ integralOpenSubgroup K r v} := by
    ext x
    simp only [Set.mem_preimage, kpTraceLinearBox, Set.mem_ofPred_eq, B,
      infiniteHomeomorph_infinite, kpTraceCompletion.finite]
    exact and_congr Iff.rfl (forall_congr' fun v => kpTraceCompletion.integral v _)
  rw [he]
  constructor
  · apply MeasurableSet.inter ((AdelicGroupPoints.infinite K GLG).continuous.measurable hb)
    change MeasurableSet {x : A | ∀ v : Global.FinitePlace K, atPlace K GLG (.inr v) x ∈ integralOpenSubgroup K r v}
    rw [Set.ofPred_forall]
    refine IsClosed.measurableSet (isClosed_iInter fun v => ?_)
    exact (integralOpenSubgroup K r v).isClosed.preimage (atPlace K GLG (.inr v)).continuous
  have hc : (exactFactors S).c = (kpLinearFactors_commonScale K r).choose :=
    (kpLinearFactors_commonScale K r).choose_spec.2 S
  rw [(exactFactors S).box B hb (by rw [hB]; exact h0) (by rw [hB]; exact ht),hc,hB,
    Finset.prod_eq_one (fun p _ => localHaar_integralOpenSubgroup K r p),mul_one]

set_option hygiene false in
local notation "M" => fun v : Global.FinitePlace K => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
private local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
private local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
private local instance (p : Global.FinitePlace K) : ((λ₀) p).IsHaarMeasure :=
  (kpLinearCompletionChart p (kpTraceCompletion p) (kpTraceCompletion.continuous p).1
    (kpTraceCompletion.continuous p).2 r).isHaarMeasure_map (localHaar K r p)

omit [CompactSpace (AdeleQuotient K)] in
theorem kpTraceCompletion.integral_volume (v : Global.FinitePlace K) : (λ₀) v (SetLike.coe ((I) v)) = 1 := by
  let E := kpLinearCompletionChart v (kpTraceCompletion v) (kpTraceCompletion.continuous v).1
    (kpTraceCompletion.continuous v).2 r
  have ho : IsOpen (SetLike.coe ((I) v) : Set (M v)) := GeneralLinearGroup.isOpen_integralSubgroup _ _
    (isOpen_kpNumberFieldIntegralRings (K := K) (.inl v))
  have hm := ho.measurableSet
  erw [kpLinearCompletionHaar,Measure.map_apply E.continuous.measurable hm,
    show E ⁻¹' (SetLike.coe ((I) v) : Set (M v)) = (integralOpenSubgroup K r v : Set _) from
      Set.ext (kpTraceCompletion.integral v),localHaar_integralOpenSubgroup]

omit [CompactSpace (AdeleQuotient K)] in
theorem kpTraceCompletion.integral_scale (v : Global.FinitePlace K) (ν : Measure (M v))
    [ν.IsHaarMeasure] : (Measure.haarScalarFactor ((λ₀) v) ν : ℝ) * ν.real (SetLike.coe ((I) v)) = 1 := by
  have : SecondCountableTopology (M v) := (kpTrace_place_topology K (r+1) (.inl v)).2.2
  have h := kpTraceCompletion.integral_volume (r := r) v
  rw [Measure.isMulLeftInvariant_eq_smul ((λ₀) v) ν, Measure.smul_apply,
    ENNReal.smul_def,smul_eq_mul] at h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one] using
    congrArg ENNReal.toReal h

end Langlands.KazhdanPatterson
