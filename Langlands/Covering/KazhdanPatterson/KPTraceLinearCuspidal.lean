import Langlands.Covering.KazhdanPatterson.KPTraceLinearOperator
import Langlands.Covering.KazhdanPatterson.KPCanonicalCuspidalTrace
import Langlands.TraceFormula.GeneralLinearCanonicalCuspidalImage

/-! # Full trace class for a linear test cuspidal at one finite place -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K]
  {r : ℕ}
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
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
open GeneralLinearGroupPoints PositiveRealTorus
local notation "A" => AdelicGroupPoints K GLG
local notation "π" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL

/-- The two-sided local slices at a finite place all have vanishing constant terms. -/
def kpTraceLinearSlices (v : Global.FinitePlace K) (f : A → ℂ) : Prop :=
  ∀ x y : A, HasVanishingConstantTerms (fun g : GeneralLinear (r+1) (FiniteCompletion K v) =>
    f (x * ofPlace K GLG (.inr v) ((localGLEquiv K (r+1) (.inr v)).symm g) * y))

theorem kpTraceLinearSlices.traceClass {v : Global.FinitePlace K} {f : A → ℂ}
    (hs : kpTraceLinearSlices v f) (ht : IsAdelicTestFunction K GLG f)
    (hi : Integrable f Measure.haar) :
    let T := canonicalIntegratedAction K GLG hGL f hi
    IsTraceClass T ∧ ∀ x, T x ∈ Cusp := by
  intro T
  have hc : ∀ x, T x ∈ Cusp := generalLinear_canonicalIntegratedAction_mem_cuspidal K (r+1)
    hGL f ht v hs hi
  refine ⟨?_, hc⟩
  let P := (Cusp).starProjection
  have hπ : ∀ g, ∀ x ∈ Cusp, π g x ∈ Cusp := fun g _ hx =>
    (canonicalFullAEL2CuspidalSubrepresentation K GLG centralSplitTorusCharacter
      parabolicDynamic hGL).apply_mem_toSubmodule g hx
  have he (x : H) : P (T x) = T (P x) := by
    have hI : Integrable (fun g => f g • π g x) Measure.haar :=
      (ht.1.1.smul (continuous_canonicalL2RightAction_orbit hGL x)).integrable_of_hasCompactSupport
        ht.2.1.smul_right
    change P (∫ g, f g • π g x ∂Measure.haar) = ∫ g, f g • π g (P x) ∂Measure.haar
    rw [← P.integral_comp_comm hI]
    apply integral_congr_ae
    filter_upwards with g
    rw [map_smul,starProjection_map_comm π (norm_canonicalL2RightAction hGL) hπ]
  let B := kpCanonicalCuspidalCompression K GLG parabolicDynamic hGL f hi
  have hB : IsTraceClass B := kpCanonicalCuspidalCompression_traceClass K GLG parabolicDynamic hGL f hi ht
  have heq : T = ((Cusp).subtypeL ∘L B) ∘L (Cusp).orthogonalProjectionOnto := by
    ext1 x
    change T x = P (T (P x))
    rw [show P (T (P x)) = T (P x) from Submodule.starProjection_eq_self_iff.mpr (hc _),← he]
    exact (Submodule.starProjection_eq_self_iff.mpr (hc x)).symm
  rw [heq]
  exact isTraceClass_sandwich B _ _ hB

end Langlands.KazhdanPatterson
