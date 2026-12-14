import Langlands.Covering.KazhdanPatterson.KPLinearCuspidalSum
import Langlands.Analysis.OperatorTraceProof

/-! # Linear cuspidal trace weights at fixed norm -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence

local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {V : Finset (FinitePlace K)}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
local notation "W" => {v // v ∉ V}

local instance weightCuspComplete : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe

local instance (S : KPLinearIndex K r) : CompleteSpace (cuspidalRealizationClosure K r S.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The positive-rank class of a linear cuspidal index. -/
def kpLinearClass (S : KPLinearIndex K r) := PositiveRankCuspidalClass.ofFixedRank S.val.isoClass

open Classical

set_option hygiene false in
local notation "H" => Lp ℂ 2 (canonicalMeasure K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)))

variable (B : H →L[ℂ] H) (d : KPLinearIndex K r → ℝ) (t : ℝ)

/-- The compression trace in the indicated norm fibre, extended by zero to all classes. -/
def kpLinearTraceWeight : PositiveRankCuspidalClass K → ℂ :=
  Function.extend kpLinearClass (fun S : KPLinearIndex K r =>
    if d S = t then operatorTrace (kpLinearCompression K r B S) else 0) 0

theorem kpLinearTraceWeight_apply (S : KPLinearIndex K r) :
    kpLinearTraceWeight B d t (kpLinearClass S) =
      if d S = t then operatorTrace (kpLinearCompression K r B S) else 0 :=
  (kpLinearIndex_injective K r).extend_apply _ _ S

theorem kpLinearTraceWeight_outside (A : PositiveRankCuspidalClass K)
    (h : A ∉ Set.range (kpLinearClass (K := K) (r := r))) : kpLinearTraceWeight B d t A = 0 :=
  Function.extend_apply' _ _ _ h

/-- Any norm selection from the compression trace expansion is absolutely summable. -/
theorem kpLinearTraceWeight_summable
    (hB : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL)) :
    Summable (kpLinearTraceWeight B d t) := by
  have h := (kpLinearCompression_hasSum K r B hB).2.summable.indicator {S | d S = t}
  have he : kpLinearTraceWeight B d t ∘ kpLinearClass (K := K) (r := r) =
      Set.indicator {S | d S = t} (fun S => operatorTrace (kpLinearCompression K r B S)) := by
    funext S
    simp only [Function.comp_apply, kpLinearTraceWeight_apply, Set.indicator, Set.mem_ofPred_eq]
  rw [← he] at h
  exact ⟨_, ((kpLinearIndex_injective K r).hasSum_iff (kpLinearTraceWeight_outside B d t)).mp h.hasSum⟩

set_option maxRecDepth 8192

variable (hfix : ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) r,
  canonicalL2LocalAction K r v g (B x) = B x)

include hfix

theorem kpLinearCompression_fixed (S : KPLinearIndex K r) (v : FinitePlace K) (hv : v ∉ V)
    (x : cuspidalRealizationClosure K r S.val) (g : FiniteLocalGL K (r + 1) v)
    (hg : g ∈ sphericalSubgroup (padicField v) r) :
    kpLinearClosureAction S.val S.property (kpLinearPlaceMap K r v g)
      (kpLinearCompression K r B S x) = kpLinearCompression K r B S x := by
  have hi := DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure
    K r S.val S.property
  have hp := starProjection_map_comm (canonicalL2RightAction K GLG centralSplitTorusCharacter hGL)
    (norm_canonicalL2RightAction hGL) hi.2.2.1 (kpLinearPlaceMap K r v g) (B x)
  exact Subtype.ext (hp.symm.trans (congrArg (cuspidalRealizationClosure K r S.val).starProjection
    (hfix v hv x g hg)))

theorem kpLinearTraceWeight_support (A : PositiveRankCuspidalClass K)
    (h : kpLinearTraceWeight B d t A ≠ 0) : KPLinearSupport r V A := by
  by_cases hm : A ∈ Set.range (kpLinearClass (K := K) (r := r))
  · obtain ⟨S, rfl⟩ := hm
    apply kpLinearSupport_of_closure S.val S.property (kpLinearCompression K r B S)
      (kpLinearCompression_fixed B hfix S)
    intro hz
    rw [kpLinearTraceWeight_apply, hz, operatorTrace_zero, ite_self] at h
    exact h rfl
  exact (h (kpLinearTraceWeight_outside B d t A hm)).elim

/-- Weighted summability with all outside tests and the same norm selector. -/
theorem kpLinearTraceWeight_summable_spherical
    (hB : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL))
    (R : Finset W) (f : ∀ w : W, SphericalHeckeAlgebra (padicField w.val) r) :
    Summable fun A => kpLinearTraceWeight B d t A * ∏ w ∈ R,
      kpSatakeEvaluation (padicField w.val) (kpLinearParameters r V A w) (f w) :=
  summable_kpSatakeEvaluation (fun w : W => padicField w.val)
    (kpLinearTraceWeight_summable B d t hB) (kpLinearParameters r V)
    (fun A h => (kpLinearTraceWeight_support B d t hfix A h).unitary) R f

set_option maxHeartbeats 1500000 in
/-- The selected traces of the products of local operators sum to the class expansion. -/
theorem kpLinearTraceWeight_hasSum_spherical
    (hB : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL))
    (R : Finset W) (f : ∀ w : W, SphericalHeckeAlgebra (padicField w.val) r) :
    HasSum (fun S : KPLinearIndex K r =>
      if d S = t then operatorTrace
        ((R.toList.map (fun w : W => kpLinearClosureHecke S.val S.property w.val (f w))).prod *
          kpLinearCompression K r B S) else 0)
      (∑' A, kpLinearTraceWeight B d t A * ∏ w ∈ R,
        kpSatakeEvaluation (padicField w.val) (kpLinearParameters r V A w) (f w)) := by
  let c := fun A => kpLinearTraceWeight B d t A * ∏ w ∈ R,
    kpSatakeEvaluation (padicField w.val) (kpLinearParameters r V A w) (f w)
  have hz : ∀ A ∉ Set.range (kpLinearClass (K := K) (r := r)), c A = 0 := by
    intro A h
    unfold c
    rw [kpLinearTraceWeight_outside B d t A h, zero_mul]
  have hinj : Function.Injective (kpLinearClass (K := K) (r := r)) := kpLinearIndex_injective K r
  have hs := (hinj.hasSum_iff hz).mpr (kpLinearTraceWeight_summable_spherical B d t hfix hB R f).hasSum
  refine hs.congr_fun ?_
  intro S
  simp only [Function.comp_apply, c, kpLinearTraceWeight_apply,
    kpLinearClosureHecke_trace S.val S.property (kpLinearCompression K r B S)
      (kpLinearCompression_fixed B hfix S) R f]
  split <;> simp only [zero_mul, kpLinearClass]

end Langlands.KazhdanPatterson
