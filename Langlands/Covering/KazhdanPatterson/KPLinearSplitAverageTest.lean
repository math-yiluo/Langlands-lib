import Langlands.Covering.KazhdanPatterson.KPTraceSplitAverageTest
import Langlands.Covering.KazhdanPatterson.KPLinearRestrictedWord
import Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionProof
import Langlands.Global.AdelicSubgroupUnimodularityProof

/-! # Descent of the linear cuspidal tests to the split average -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
open scoped Classical CategoryTheory.MonObj
open MeasureTheory CategoryTheory AlgebraicGeometry

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open GeneralLinearGroupPoints ArchimedeanUnitary

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type) [Field K] [NumberField K] (r : ℕ)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "G" => AdelicGroupPoints K GLG
local notation "e∞" => infiniteHomeomorph K (r+1)
local notation "R" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL

/-- Common positive scalar in adelic group scheme coordinates, parametrized by log idele norm. -/
def kpLinearLogScalar (t : ℝ) : G := ofInfinite K GLG ((e∞).symm (kpLogScalar K (r+1) t))

theorem kpLinearLogScalar_mem (t : ℝ) : kpLinearLogScalar K r t ∈ canonicalSubgroup K GLG := by
  apply (mem_splitCentre_iff K (r+1) (Nat.succ_pos r) _).mp
  rw [kpLinearLogScalar, adelicHomeomorph_ofInfinite, ContinuousMulEquiv.apply_symm_apply]
  let u := PositiveRealTorus.expUnit (t / (Module.finrank ℚ K : ℝ))
  exact ⟨PositiveRealIdeles.full K u, ⟨u,rfl⟩,
    AdelicGL.scalar_infiniteIdelesInclusion K (r+1) (PositiveRealIdeles.infinite K u)⟩

theorem kpLinearLogScalar_action (t : ℝ) (w : H) : R (kpLinearLogScalar K r t) w = w :=
  canonicalL2RightAction_of_central K r _
    (fun b => (Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center K GLG
      (kpLinearLogScalar_mem K r t)) b).symm) (Subgroup.mem_sup_left (kpLinearLogScalar_mem K r t)) w

variable {K r}
section Infinite
variable [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r)
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p
attribute [local instance] kpLinearFactorsCuspidalComplete

theorem kpLinearInfiniteRepresentation_logScalar (t : ℝ) (w : (kpLinearFactors S).H) :
    kpLinearInfiniteRepresentation S (kpLogScalar K (r+1) t) w = w := by
  obtain ⟨j, -, hj⟩ := (kpLinearFactors S).infiniteOccurrence
  exact j.injective ((hj ((e∞).symm (kpLogScalar K (r+1) t)) w).trans
    (kpLinearLogScalar_action K r t (j w)))

private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)

theorem kpLinearInfiniteOperator_eq_of_splitAverage_eq {k l : SmoothCompactKernel K (r+1)}
    (he : kpArchSplitAverage k = kpArchSplitAverage l) :
    kpLinearInfiniteOperator S k = kpLinearInfiniteOperator S l := by
  have h := integratedKernel_eq_of_splitAverage_eq (leftHaarMeasure K (r+1))
    (kpLinearInfiniteRepresentation S) (kpLinearInfiniteRepresentation_irreducible S).1
    (Nat.succ_pos r) (kpLinearInfiniteRepresentation_logScalar S) he
  exact ContinuousLinearMap.ext fun w => (kpLinearInfiniteOperator_integrated S k w).trans
    ((DFunLike.congr_fun h w).trans (kpLinearInfiniteOperator_integrated S l w).symm)

end Infinite

variable (V : Finset (Global.FinitePlace K))
  (f : ∀ v : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))

private theorem translate_test (k : SmoothCompactKernel K (r+1)) (t : ℝ) (g : G) :
    kpLinearRestrictedTest V k f (kpLinearLogScalar K r t * g) =
      k.val.val (kpLogScalar K (r+1) t * e∞ (infinite K GLG g)) *
        (if ∀ p ∉ V, atPlace K GLG (.inr p) g ∈ integralOpenSubgroup K r p then
          ∏ p ∈ V, f p (atPlace K GLG (.inr p) g) else 0) := by
  simp only [kpLinearRestrictedTest, restrictedAdelicTest, Set.indicator_apply, Set.mem_ofPred_eq,
    kpLinearLogScalar, map_mul, atPlace_inr_ofInfinite, one_mul, infinite_ofInfinite,
    ContinuousMulEquiv.apply_symm_apply]
  split <;> simp

/-- The full adelic action only sees the average of the archimedean kernel along
positive scalars. This holds before restriction to the cuspidal subspace. -/
theorem kpLinearRestrictedAction_eq_of_splitAverage_eq {k l : SmoothCompactKernel K (r+1)}
    (he : kpArchSplitAverage k = kpArchSplitAverage l) :
    kpLinearRestrictedAction V k f = kpLinearRestrictedAction V l f := by
  ext1 w
  let d (g : G) := kpMeanLogDet K (r+1) (e∞ (infinite K GLG g))
  have hd : Continuous d :=
    ((kpSplitLog.continuous.comp
      (AdelicBlockDeterminantCharacter.infiniteDeterminantNorm K (r+1)).continuous).div_const
        ((r+1 : ℕ) : ℝ)).comp ((e∞).continuous.comp (infinite K GLG).continuous)
  have hz : Continuous (kpLinearLogScalar K r) := (ofInfinite K GLG).continuous.comp
    ((e∞).symm.continuous.comp (continuous_kpLogScalar K (r+1)))
  have h (t : ℝ) (g : G) : d (kpLinearLogScalar K r t * g) = t + d g := by
    simp only [d, kpLinearLogScalar, map_mul, infinite_ofInfinite,
      ContinuousMulEquiv.apply_symm_apply, kpMeanLogDet_scalar K (r+1) (Nat.succ_pos r)]
  let F (a : SmoothCompactKernel K (r+1)) (g : G) := kpLinearRestrictedTest V a f g • R g w
  have hi (a : SmoothCompactKernel K (r+1)) : Integrable (F a) Measure.haar := by
    have ht := kpLinearRestrictedTest_regular V a f
    exact (ht.1.1.smul (continuous_canonicalL2RightAction_orbit hGL w)).integrable_of_hasCompactSupport
      ht.2.1.smul_right
  change (∫ g, F k g ∂Measure.haar) = ∫ g, F l g ∂Measure.haar
  rw [kpIntegral_height_slab Measure.haar d hd.measurable _ hz.measurable h _ (hi k),
    kpIntegral_height_slab Measure.haar d hd.measurable _ hz.measurable h _ (hi l)]
  apply integral_congr_ae
  filter_upwards with g
  simp only [F, translate_test, map_mul, Module.End.mul_apply, kpLinearLogScalar_action,
    integral_smul_const, integral_mul_const]
  exact congrArg (fun c : ℂ => (c * _) • R g w) (congrFun he (e∞ (infinite K GLG g)))

/-- Invariance for arbitrary words, including the empty word, at every label. -/
theorem kpLinearRestrictedWordTrace_eq_of_splitAverage_eq [CompactSpace (AdeleQuotient K)]
    (d : KPLinearIndex K r → ℝ) (t : ℝ) {k l : SmoothCompactKernel K (r+1)}
    (he : kpArchSplitAverage k = kpArchSplitAverage l)
    (u : List ({v // v ∉ V} × Fin (r+2) × Bool)) :
    kpLinearRestrictedWordTrace V k f d t u = kpLinearRestrictedWordTrace V l f d t u := by
  unfold kpLinearRestrictedWordTrace
  rw [kpLinearRestrictedAction_eq_of_splitAverage_eq V f he]

end Langlands.KazhdanPatterson
