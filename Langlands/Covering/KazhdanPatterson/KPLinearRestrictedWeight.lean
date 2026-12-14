import Langlands.Covering.KazhdanPatterson.KPLinearRestrictedTest

/-! # Haar-normalized cuspidal terms of a restricted linear test -/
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

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
variable (V : Finset (FinitePlace K)) (g : SmoothCompactKernel K (r + 1))
  (f : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
  (d : KPLinearIndex K r → ℝ) (t : ℝ)

open Langlands.Unramified Classical
local notation "W" => {v // v ∉ V}

local instance (p : FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

attribute [local instance] kpLinearFactorsCuspidalComplete

/-- The factor converting an adelic trace to a product of local traces. -/
def kpLinearNormalization (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (r : ℕ) : ℂ := ((kpLinearFactors_commonScale K r).choose : ℂ)⁻¹

theorem kpLinearNormalization_mul_scale (S : KPLinearIndex K r) :
    kpLinearNormalization K r * (kpLinearFactors S).scale = 1 := by
  rw [kpLinearNormalization, (kpLinearFactors_commonScale K r).choose_spec.2 S]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
    (kpLinearFactors_commonScale K r).choose_spec.1.ne')

/-- The norm-selected cuspidal trace with product Haar normalization. -/
def kpLinearRestrictedWeight (A : PositiveRankCuspidalClass K) : ℂ :=
  kpLinearNormalization K r * kpLinearTraceWeight (kpLinearRestrictedAction V g f) d t A

theorem kpLinearRestrictedWeight_summable : Summable (kpLinearRestrictedWeight V g f d t) :=
  (kpLinearTraceWeight_summable _ d t (kpLinearRestrictedAction_traceClass V g f)).mul_left _

theorem kpLinearRestrictedWeight_support (A : PositiveRankCuspidalClass K)
    (h : kpLinearRestrictedWeight V g f d t A ≠ 0) : KPLinearSupport r V A :=
  kpLinearTraceWeight_support _ d t (kpLinearRestrictedAction_fixed V g f) A (right_ne_zero_of_mul h)

theorem kpLinearRestrictedWeight_summable_spherical (R : Finset W)
    (h : ∀ w : W, SphericalHeckeAlgebra (padicField w.val) r) :
    Summable fun A => kpLinearRestrictedWeight V g f d t A * ∏ w ∈ R,
      kpSatakeEvaluation (padicField w.val) (kpLinearParameters r V A w) (h w) :=
  summable_kpSatakeEvaluation (fun w : W => padicField w.val)
    (kpLinearRestrictedWeight_summable V g f d t) (kpLinearParameters r V)
    (fun A hA => (kpLinearRestrictedWeight_support V g f d t A hA).unitary) R h

/-- The class expansion equals the sum of normalized traces with the outside
Hecke operators inserted on each summand. -/
theorem kpLinearRestrictedWeight_hasSum_spherical (R : Finset W)
    (h : ∀ w : W, SphericalHeckeAlgebra (padicField w.val) r) :
    HasSum (fun S : KPLinearIndex K r => kpLinearNormalization K r *
      (if d S = t then operatorTrace
        ((R.toList.map (fun w : W => kpLinearClosureHecke S.val S.property w.val (h w))).prod *
          kpLinearCompression K r (kpLinearRestrictedAction V g f) S) else 0))
      (∑' A, kpLinearRestrictedWeight V g f d t A * ∏ w ∈ R,
        kpSatakeEvaluation (padicField w.val) (kpLinearParameters r V A w) (h w)) := by
  simp only [kpLinearRestrictedWeight, mul_assoc, tsum_mul_left]
  exact (kpLinearTraceWeight_hasSum_spherical _ d t (kpLinearRestrictedAction_fixed V g f)
    (kpLinearRestrictedAction_traceClass V g f) R h).mul_left _

/-- An attached system outside `V` gives the full product with no remaining
adelic measure factor. -/
theorem kpLinearRestrictedWeight_apply (S : KPLinearIndex K r)
    {s : SpectralSystem (FinitePlace K) (r + 1)}
    (hs : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.val.isoClass s)
    (hV : s.exceptional ⊆ V) :
    kpLinearRestrictedWeight V g f d t (kpLinearClass S) =
      (if d S = t then ∏ v ∈ V, Character.distribution (localHaar K r v) ((kpLinearFactors S).ρ v)
        ((kpLinearFactors S).admissible v) (f v) else 0) * operatorTrace (kpLinearInfiniteOperator S g) := by
  have ht := (kpLinearCompression_hasSum K r _ (kpLinearRestrictedAction_traceClass V g f)).1 S
  have he := kpLinearFactors_trace S V g f (kpLinearRestrictedTest_integrable V g f) ht
  rw [ite_eq_left (kpLinearFactors_fixedLines_of_system S hs hV)] at he
  rw [kpLinearRestrictedWeight, kpLinearTraceWeight_apply]
  by_cases hd : d S = t
  · rw [ite_eq_left hd, ite_eq_left hd]
    unfold kpLinearCompression kpLinearRestrictedAction kpLinearRestrictedTest
    rw [he, ← mul_assoc, ← mul_assoc, kpLinearNormalization_mul_scale, one_mul, mul_comm]
  · rw [ite_eq_right hd, ite_eq_right hd, mul_zero, zero_mul]

end Langlands.KazhdanPatterson
