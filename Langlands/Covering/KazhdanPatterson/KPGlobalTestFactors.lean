import Langlands.Covering.KazhdanPatterson.KPGlobalSummand
import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport

/-! # Simultaneous detection of the finite and infinite factors of a global test -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Global.PositiveRealTorus Langlands.HarmonicAnalysis GlobalizationTensor
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
attribute [local instance] globalTestIsAffine globalTestSmooth kpLinearFactorsCuspidalComplete
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r+1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter parabolicDynamic hGL
local notation "A" => AdelicGroupPoints K GLG
private local instance (p : FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K GLG (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

variable (V : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K (r+1) v)) (g : SmoothCompactKernel K (r+1))

/-- The chart pullback used to compare the geometric tensor with the restricted trace formula. -/
def kpSchemeTest (v : FinitePlace K) : SchwartzBruhat (PlaceGroupPoints K GLG (.inr v)) :=
  Hecke.TestFunction.pullback (localGLHomeomorph K (r+1) (.inr v)).toHomeomorph (Φ v)

theorem kpSchemeTest_eq : fullTest K (r+1) V Φ g = kpLinearRestrictedTest V g (kpSchemeTest Φ) := by
  funext y
  let d := GeneralLinearGroupPoints.adelicHomeomorph K (r+1)
  let Y := awayComponent K (r+1) V (d y)
  let good : Set A := {x | ∀ v ∉ V, atPlace K GLG (.inr v) x ∈ integralOpenSubgroup K r v}
  have hp (v : FinitePlace K) : finiteComponent K (r+1) v (d y) =
      localGLHomeomorph K (r+1) (.inr v) (atPlace K GLG (.inr v) y) :=
    finiteComponent_adelicHomeomorph K (r+1) v y
  have ht : Y ∈ FiniteAdelicGL.awayIntegral K (r+1) (· ∈ V) ↔ y ∈ good := by
    rw [FiniteAdelicGL.mem_awayIntegral]
    change (∀ v : {v : FinitePlace K // v ∉ V}, finiteComponent K (r+1) v.val (d y) ∈
      FiniteAdelicGL.localIntegral K (r+1) v.val) ↔ _
    constructor
    · intro h v hv
      have hm := h ⟨v,hv⟩
      rw [hp] at hm
      exact hm
    · intro h v
      rw [hp]
      exact h v.val v.property
  unfold fullTest kpLinearRestrictedTest restrictedAdelicTest
  rw [adelicTestTensor_finiteTest,← GeneralLinearGroupPoints.infiniteHomeomorph_infinite]
  let b := g.val.val (GeneralLinearGroupPoints.infiniteHomeomorph K (r+1) (infinite K GLG y))
  change b * ((∏ v : V, Φ v.val (finiteComponent K (r+1) v.val (d y))) *
    awayCharacteristic K (r+1) V Y) = good.indicator _ y
  by_cases hy : y ∈ good
  · rw [Set.indicator_of_mem hy,awayCharacteristic_of_mem K (r+1) V (ht.mpr hy),mul_one]
    simp_rw [hp]
    rw [← Finset.prod_attach V]
    rfl
  · rw [Set.indicator_of_notMem hy, show awayCharacteristic K (r+1) V Y = 0 from
      Set.indicator_of_notMem (ht.not.mpr hy) _,mul_zero,mul_zero]

private theorem trace_transfer
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E ≃ₗᵢ[ℂ] F) (B : E →L[ℂ] E) (R : F →L[ℂ] F)
    (hU : ∀ φ, U (B φ) = R (U φ)) (hB : IsTraceClass B) :
    IsTraceClass R ∧ operatorTrace R = operatorTrace B := by
  let C := U.toLinearIsometry.toContinuousLinearMap
  let D := U.symm.toLinearIsometry.toContinuousLinearMap
  have hL : (C.comp B).comp D = R := ContinuousLinearMap.ext fun φ => by
    change U (B (U.symm φ)) = R φ
    rw [hU, U.apply_symm_apply]
  have hR : B.comp (D.comp C) = B := ContinuousLinearMap.ext fun φ => by
    change B (U.symm (U φ)) = B φ
    rw [U.symm_apply_apply]
  obtain ⟨htc, -, htr⟩ := operatorTraceCyclicity E F B C D hB
  rw [hL] at htc
  rw [hL, hR] at htr
  exact ⟨htc, htr⟩

private theorem canonical_nonzero (h : HasNonzeroCuspidalGlobalTestTrace K r V Φ g)
    (hf : Integrable (fullTest K (r+1) V Φ g) (Measure.haar : Measure A)) :
    let B := canonicalIntegratedAction K GLG hGL _ hf
    IsTraceClass B ∧ (∀ x, B x ∈ Cusp) ∧ operatorTrace B ≠ 0 := by
  let T := Gm (Spec (CommRingCat.of K))
  let i : T.toGrp ⟶ GLG := GroupScheme.GeneralLinear.scalarTorus (Fin (r+1)) (CommRingCat.of K)
  have hG := isConnectedReductive_generalLinear K (Fin (r+1))
  let : Nonempty (Fin (r+1)) := ⟨⟨0,Nat.succ_pos r⟩⟩
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r+1)) K
  have hj := isSplitComponent_canonicalRestrictionComponent K GLG
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  let : (characterRestrict i).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hG
  let : (Measure.haar : Measure (normOneSubgroup K GLG)).IsMulRightInvariant :=
    normOneHaarRightInvariant K GLG hG.smooth hG.connectedSpace
  let e := splitTorus.gmIso (Spec (CommRingCat.of K))
  obtain ⟨_,ht,hc,hne⟩ := h
  let B := haarQuotientL2IntegratedAction K GLG T i hi PUnit e hs.1.2 Measure.haar _ hf
  let R := canonicalIntegratedAction K GLG hG _ hf
  let U := splitComponentL2Equiv K GLG hj hs
  have hU (x) : U (B x) = R (U x) :=
    splitComponentL2Equiv_integratedAction K GLG hi hj hs Measure.haar _ hf PUnit e x
  obtain ⟨htR,he⟩ := trace_transfer U B R hU ht
  refine ⟨htR,?_,ne_of_eq_of_ne he hne⟩
  intro x
  apply (mem_splitComponentFullAEL2CuspidalSubmodule_iff K GLG parabolicDynamic hG hi hj hs _).mpr
  change U.symm (R x) ∈ _
  rw [← U.apply_symm_apply x,← hU,U.symm_apply_apply]
  exact hc _

variable [CompactSpace (AdeleQuotient K)]

private theorem exists_compression (h : HasNonzeroCuspidalGlobalTestTrace K r V Φ g) :
    ∃ S : KPLinearIndex K r, operatorTrace
      (kpLinearCompression K r (kpLinearRestrictedAction V g (kpSchemeTest Φ)) S) ≠ 0 := by
  have hI := kpLinearRestrictedTest_integrable V g (kpSchemeTest Φ)
  have h' : ∀ (f : A → ℂ), f = fullTest K (r+1) V Φ g →
      ∀ hf : Integrable f (Measure.haar : Measure A),
      let B := canonicalIntegratedAction K GLG hGL f hf
      IsTraceClass B ∧ (∀ x, B x ∈ Cusp) ∧ operatorTrace B ≠ 0 := by
    rintro f rfl hf
    exact canonical_nonzero V Φ g h hf
  let B := kpLinearRestrictedAction V g (kpSchemeTest Φ)
  obtain ⟨ht,hc,hne⟩ := h' _ (kpSchemeTest_eq V Φ g).symm hI
  have : CompleteSpace Cusp := (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG
    centralSplitTorusCharacter parabolicDynamic hGL).completeSpace_coe
  obtain ⟨ht',he⟩ := compression_trace_of_range Cusp B ht hc
  have H := (kpLinearCompression_hasSum K r B ht').2
  by_contra! hz
  apply hne
  refine he.symm.trans (H.tsum_eq.symm.trans ?_)
  change ∑' S : KPLinearIndex K r, operatorTrace (kpLinearCompression K r B S) = 0
  simp only [B,hz,tsum_zero]

def KPGlobalTestFactorsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
    (V : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K (r+1) v))
    (g : SmoothCompactKernel K (r+1)), HasNonzeroCuspidalGlobalTestTrace K r V Φ g →
    ∃ S : KPLinearIndex K r, (kpLinearFactors S).HasFixedLinesOutside V ∧
      operatorTrace (kpLinearInfiniteOperator S g) ≠ 0 ∧ ∀ v ∈ V,
        Character.distribution (localHaar K r v) ((kpLinearFactors S).ρ v)
          ((kpLinearFactors S).admissible v) (kpSchemeTest Φ v) ≠ 0

theorem kpGlobalTestFactors : KPGlobalTestFactorsStatement := by
  intro K _ _ _ r V Φ g h
  obtain ⟨S,hS⟩ := exists_compression V Φ g h
  have ht := (kpLinearCompression_hasSum K r _ (kpLinearRestrictedAction_traceClass V g (kpSchemeTest Φ))).1 S
  have he := kpLinearFactors_trace S V g _ (kpLinearRestrictedTest_integrable V g (kpSchemeTest Φ)) ht
  have hne := ne_of_eq_of_ne he.symm hS
  split at hne
  · rename_i hf
    exact ⟨S,hf,right_ne_zero_of_mul (left_ne_zero_of_mul hne),
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne)⟩
  exact (hne rfl).elim

#check KPGlobalTestFactorsStatement
end Langlands.KazhdanPatterson
