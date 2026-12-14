import Langlands.Covering.KazhdanPatterson.KPCanonicalCuspidalTrace
import Langlands.Covering.KazhdanPatterson.KPLinearFactors
import Langlands.Global.AdelicRestrictedProductTest
import Langlands.GroupScheme.GeneralLinearSmoothFunctions
import Langlands.TraceFormula.MultiPlace.AdelicSplitting

/-! # Restricted linear tests and their cuspidal operators -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open Langlands.Correspondence CompletionPadic

local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "U" => integralOpenSubgroup K r
local notation "e∞" => GeneralLinearGroupPoints.infiniteHomeomorph K (r + 1)
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL

variable (V : Finset (FinitePlace K)) (g : SmoothCompactKernel K (r + 1))
  (f : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))

/-- The finite tests outside `V` are replaced by the integral subgroup indicators. -/
def kpLinearRestrictedTest : AdelicGroupPoints K GLG → ℂ :=
  restrictedAdelicTest U V (fun x => g.val.val (e∞ x)) f

theorem kpLinearRestrictedTest_regular : IsAdelicTestFunction K GLG (kpLinearRestrictedTest V g f) := by
  refine isAdelicTestFunction_restrictedProduct K GLG (glIntegralFamily K (r + 1))
    (isUniformlyIntegral_glIntegralFamily K (r + 1)) (eventually_mem_integralOpenSubgroup K r)
    (isOpen_glIntegralSubgroup K (r + 1)) (isCompact_glIntegralSubgroup K (r + 1)) V
    (fun x => g.val.val (e∞ x)) ((ArchimedeanGL.continuous K (r + 1) g.val).comp (e∞).continuous)
    (g.property.comp_homeomorph (e∞).toHomeomorph) ?_ (fun p => (f p).val) (fun p _ => (f p).property)
  exact ((GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv K (r + 1)).symm g.val).property

theorem kpLinearRestrictedTest_integrable : Integrable (kpLinearRestrictedTest V g f) Measure.haar := by
  have h := kpLinearRestrictedTest_regular V g f
  exact h.1.1.integrable_of_hasCompactSupport h.2.1

/-- The ambient action in the full adelic Haar convention. -/
def kpLinearRestrictedAction : Lp ℂ 2 (canonicalMeasure K GLG) →L[ℂ] Lp ℂ 2 (canonicalMeasure K GLG) :=
  canonicalIntegratedAction K GLG hGL _ (kpLinearRestrictedTest_integrable V g f)

local instance restrictedCuspComplete : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe

theorem kpLinearRestrictedAction_traceClass :
    IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L kpLinearRestrictedAction V g f ∘L (Cusp).subtypeL) :=
  kpCanonicalCuspidalCompression_traceClass K GLG parabolicDynamic hGL _
    (kpLinearRestrictedTest_integrable V g f) (kpLinearRestrictedTest_regular V g f)

theorem kpLinearRestrictedTest_left (v : FinitePlace K) (hv : v ∉ V)
    (k : PlaceGroupPoints K GLG (.inr v)) (hk : k ∈ U v) (a : AdelicGroupPoints K GLG) :
    kpLinearRestrictedTest V g f (ofPlace K GLG (.inr v) k * a) = kpLinearRestrictedTest V g f a := by
  let Ω := offSubgroup K GLG V (fun p => (U p).toSubgroup)
  have he (p : FinitePlace K) (hp : p ≠ v) :
      atPlace K GLG (.inr p) (ofPlace K GLG (.inr v) k) = 1 :=
    atPlace_ofPlace_of_ne K GLG _ _ (by simpa using hp) k
  have hΩ : ofPlace K GLG (.inr v) k ∈ Ω := by
    intro p _
    by_cases h : p = v
    · subst p
      rw [atPlace_ofPlace_same]
      exact hk
    rw [he p h]
    exact one_mem _
  let ψ := fun x => g.val.val (e∞ (infinite K GLG x)) * ∏ p ∈ V, f p (atPlace K GLG (.inr p) x)
  change (Ω : Set _).indicator ψ (ofPlace K GLG (.inr v) k * a) = (Ω : Set _).indicator ψ a
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, Ω.mul_mem_cancel_left hΩ]
  split
  · unfold ψ
    rw [map_mul, MultiPlace.infinite_of_finitePlace, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [map_mul, he p (ne_of_mem_of_not_mem hp hv), one_mul]
  · rfl

theorem kpLinearRestrictedAction_fixed (v : FinitePlace K) (hv : v ∉ V)
    (x : Lp ℂ 2 (canonicalMeasure K GLG)) (k : FiniteLocalGL K (r + 1) v)
    (hk : k ∈ sphericalSubgroup (padicField v) r) :
    canonicalL2LocalAction K r v k (kpLinearRestrictedAction V g f x) = kpLinearRestrictedAction V g f x := by
  let : TopologicalSpace (FiniteLocalGL K (r + 1) v) := canonicalTopology K r v
  have h : (localChart K r v).symm k ∈ U v := by
    apply (mem_glIntegralSubgroup_iff K r v _).mpr
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hk
  exact kpCanonicalIntegratedAction_fixed K GLG hGL _ (kpLinearRestrictedTest_integrable V g f) _
    (kpLinearRestrictedTest_left V g f v hv _ h) x

end Langlands.KazhdanPatterson
