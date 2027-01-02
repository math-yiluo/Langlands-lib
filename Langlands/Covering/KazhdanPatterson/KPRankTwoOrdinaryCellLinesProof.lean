import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCellLinesStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinarySmoothCutoffProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordCellProof
import Langlands.Covering.KazhdanPatterson.KPJointCoverInitial
import Langlands.Covering.KazhdanPatterson.KPRankTwoGeometricPeriodAsymptotic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic Langlands.TraceFormula Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open GeneralLinearGroupPoints NumberField IsDedekindDomain CompletionPadic
open Langlands.ClassFieldTheory.Global.Artin

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)


open RankTwoMoments KPArchRadial KPTraceCoverData GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance (K : Type) [Field K] [NumberField K] (v : Global.FinitePlace K) :
    TotallyDisconnectedSpace (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 v

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.Global.RestrictionSplitCentre
open scoped _root_.Topology NNReal
set_option quotPrecheck false
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.GroupScheme.RealTorusSpace
attribute [local irreducible] family
open Langlands.Global.AdelicSiegelFactors Langlands.Correspondence
open scoped CompactlySupported
open private undo_chart action_from_integral from Langlands.Covering.KazhdanPatterson.KPOrdinaryWordCellProof

private theorem cell_error {O D F J : ℝ → ℂ} {c d : ℂ}
    (ht : Tendsto D atTop (𝓝 d)) (ho : Tendsto (fun r => O r - F r) atTop (𝓝 (c * d)))
    (he : ∀ r, c * (D r + J r) = O r) :
    Tendsto (fun r => F r - c * J r) atTop (𝓝 0) := by
  have h := (ht.const_mul c).sub ho
  rw [sub_self] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← he]
  ring

private theorem cell_lines {W : Type} (w : W) {c : ℂ} {J F : ℝ → List (W × ℕ × ℤ) → ℂ}
    (h : LineAsymptotic atTop id (fun r l =>
      J r ((w,4,-2) :: l) - 8 * J r ((w,2,-1) :: l) + 16 * J r l))
    (he : ∀ l, Tendsto (fun r => F r l - c * J r l) atTop (𝓝 0)) :
    LineAsymptotic atTop id (fun r l => F r ((w,4,-2) :: l) - 8 * F r ((w,2,-1) :: l) + 16 * F r l) := by
  obtain ⟨t,ht,ha⟩ := h
  refine ⟨_,ht.scale c,fun l => ?_⟩
  obtain ⟨a,hl⟩ := ha l
  have herr := ((he ((w,4,-2) :: l)).sub ((he ((w,2,-1) :: l)).const_mul 8)).add ((he l).const_mul 16)
  have hlim := (hl.const_mul c).add herr
  simp only [mul_zero, sub_zero, add_zero] at hlim
  refine ⟨c * a, hlim.congr' (Eventually.of_forall fun r => ?_)⟩
  dsimp only
  ring

attribute [local irreducible] IsTraceClass leftModulus operatorTrace
  GroupScheme.GeneralLinear.corepresentableBy discreteSpectrum
  kpTraceLinearUnitary kpTraceLinearAction jointMomentScale ordinaryAction isometryConj

set_option maxHeartbeats 7800000 in
/-- The ordinary scaled complementary cell term has a line asymptotic after
inserting the squared normalized discriminant at any outside place. -/
theorem kpRankTwoOrdinaryCellLines : KPRankTwoOrdinaryCellLinesStatement := by
  intro K _ _ _ _ G N Δ X ν P U
  let : MeasurableSpace X := borel _
  have : BorelSpace X := ⟨rfl⟩
  have : IsFiniteMeasure ν := finite_ordinaryPeriodMeasure K
  obtain ⟨A,hA,hρ,hmax,hm,_,ht,h⟩ := kpRankTwoOrdinarySmoothCutoff K
  refine ⟨A,hA,hρ,hmax,?_⟩
  intro D _ _ _ _ α _ b c V g f B hB W F w
  have := (kpTraceLinearUnitary.haar (K := K) (r := 1)).1
  have : T2Space (↥N) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
  have : DiscreteTopology Δ := kpTraceNormOneRational_discrete K 2
  have : T1Space (↥N) := T2Space.t1Space
  let := leftQuotient_t2Space Δ Subgroup.isClosed_of_discreteTopology
  have hd : ∀ r, IsCompact (D r) := isCompact_splitQuotientCutoff K hA hρ 1
  have hm' : ∀ r, MeasurableSet (D r) := fun r => (hd r).measurableSet
  have ho := cutoff_compl_tendsto ν hm' (eventually_mem_splitQuotientCutoff K hA hρ 1)
  let p := kpLinearCompletionTests (r := 1) kpTraceCompletion kpTraceCompletion.continuous V f
  have hf := kpLinearRestrictedTest_regular V g p
  let u : C_c(AdelicGroupPoints K G, ℂ) := ⟨⟨kpLinearRestrictedTest V g p,hf.1.1⟩,hf.2.1⟩
  have hu : LeftFixedOutside V u := by
    intro v k x
    let : TopologicalSpace (FiniteLocalGL K (1 + 1) v.val) := canonicalTopology K 1 v.val
    have hk : (localChart K 1 v.val).symm k.val ∈ integralOpenSubgroup K 1 v.val := by
      apply (mem_glIntegralSubgroup_iff K 1 v.val _).mpr
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact k.property
    exact kpLinearRestrictedTest_left V g p v.val v.property _ hk x
  have he : B = (1 : ℂ) • ordinaryAction (F := K) u := by
    rw [one_smul]
    unfold ordinaryAction
    rfl
  obtain ⟨J,hJ,hcut⟩ := h V u hf hu B 1 he
  apply cell_lines w (c := c) (hJ w)
  intro l
  let t := kpJointFiniteLinear V (fun v => f v)
  let a := g.val.val ∘ (jointCoordinates K).symm
  let M := jointMomentScale V l
  let T := ordinaryWordOperator (K := K) V l * B
  let t' := kpJointWordLinear (tameLetters l) t
  have hw := (kpOrdinaryWordConvolution K V g f).2 l
  have hk := undo_chart (adelicHomeomorph K 2) (kpJointFullLinearTest a t') hw.1 hw.2.1
  have ha := action_from_integral (K := K) T M (jointPeriodTest hk.1 hk.2) hw.2.2
  have hdisc := discrete_word_traceClass (K := K) (V := V) B hB l
  have hlim := kpOrdinaryWordCell K α b D hm' hd ho V g f hB 1 l
  simp only [mul_one, one_mul] at hlim
  refine cell_error (O := fun r => ordinaryJointPeriod α V D a t 1 r l) (F := fun r => F r l)
    (J := fun r => J r l) (c := c) (ordinaryCutoffTrace_tendsto (K := K) T hdisc hm ht) hlim ?_
  intro r
  rw [hcut l hdisc _ M ha r, mul_left_comm]
  unfold c
  rw [jointPeriod_cutoff α hk.1 hk.2]
  simp only [ordinaryJointPeriod, mul_one, D, splitQuotientCutoff,
    funext (LeftCosetSpace.rightTranslate_one _)]
  rfl

end Langlands.KazhdanPatterson
