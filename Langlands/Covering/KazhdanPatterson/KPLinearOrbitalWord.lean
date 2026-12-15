import Langlands.Covering.KazhdanPatterson.KPLinearRestrictedWord
import Langlands.Covering.KazhdanPatterson.KPMatchedTraceProduct
import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport
import Langlands.TraceFormula.IsotypicHeckeFactorization
import Langlands.TraceFormula.L2Factorization.AdelicSetting

/-! # Normalization of linear word traces for orbital matching -/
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

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
variable (V : Finset (Global.FinitePlace K)) (g : SmoothCompactKernel K (r + 1))
open Langlands.Unramified Classical
local notation "W" => {v // v ∉ V}

private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

attribute [local instance] kpLinearFactorsCuspidalComplete
open Langlands.BaseChange KPSphericalCuspidalFamily NumberField IsDedekindDomain

set_option quotPrecheck false
local notation "Word" => List (W × Fin (r + 2) × Bool)
open GlobalClassFieldTheory.Reciprocity
open scoped NNReal
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option hygiene false in
local notation "Fv" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
set_option hygiene false in
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (Fv p)
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
variable (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
  (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm)
  (f : ∀ p : V, SchwartzBruhat (M p.val)) (d : KPLinearIndex K r → ℝ) (t : ℝ)

omit [CompactSpace (AdeleQuotient K)] in
theorem kpLinearCompletionTests_prod_smul (a : V → ℂ) :
    kpLinearRestrictedTest V g (kpLinearCompletionTests e he V (fun p => a p • f p)) =
      fun x => (∏ p, a p) * kpLinearRestrictedTest V g (kpLinearCompletionTests e he V f) x := by
  funext x
  simp only [kpLinearRestrictedTest, restrictedAdelicTest, Set.indicator_apply]
  split
  · rw [← Finset.prod_attach V, ← Finset.prod_attach V,
      show V.attach = (Finset.univ : Finset V) by ext; simp]
    rw [mul_left_comm (∏ p, a p), ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [kpLinearCompletionTests, dite_eq_left p.property, kpLinearCompletionTests, dite_eq_left p.property]
    rfl
  · rw [mul_zero]

omit [CompactSpace (AdeleQuotient K)] in
theorem kpLinearRestrictedAction_prod_smul (a : V → ℂ) :
    kpLinearRestrictedAction V g (kpLinearCompletionTests e he V (fun p => a p • f p)) =
      (∏ p, a p) • kpLinearRestrictedAction V g (kpLinearCompletionTests e he V f) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [smul_apply, kpLinearRestrictedAction, kpLinearRestrictedAction,
    L2Factorization.canonicalIntegratedAction_apply, L2Factorization.canonicalIntegratedAction_apply,
    ← integral_smul]
  simp only [kpLinearCompletionTests_prod_smul, mul_smul]

theorem kpLinearRestrictedWordTrace_prod_smul (a : V → ℂ) (l : Word) :
    kpLinearRestrictedWordTrace V g (kpLinearCompletionTests e he V (fun p => a p • f p)) d t l =
      (∏ p, a p) * kpLinearRestrictedWordTrace V g (kpLinearCompletionTests e he V f) d t l := by
  unfold kpLinearRestrictedWordTrace kpTraceLinearWordTrace
  rw [kpLinearRestrictedAction_prod_smul, mul_left_comm (∏ p, a p)]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro S
  split
  · rw [kpLinearCompression, kpLinearCompression, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
      operatorTrace_smul_any]
    rfl
  · rw [mul_zero]

/-- The factor on the restricted word trace of the unscaled ordinary tests,
written using the displayed Haar ratios and the infinite power scale. -/
def kpOrbitalWordScale (n : ℕ) (s : V → ℝ≥0) (r : ℕ) : ℂ :=
  (∏ p, (s p : ℂ)) / (kpInfinitePowerScale K (r + 1) n : ℂ)

theorem kpLinearRestrictedWordTrace_orbital {n : ℕ} [NeZero n] {c : ℤ}
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c)
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n) (s : V → ℝ≥0) (l : Word) :
    kpLinearRestrictedWordTrace V g (kpLinearCompletionTests e he V
      (fun p => kpMatchedTraceScale (Fv p.val) (r + 1) n c (s p) • f p)) d t l =
      kpOrbitalWordScale V n s r *
        kpLinearRestrictedWordTrace V g (kpLinearCompletionTests e he V f) d t l := by
  rw [kpLinearRestrictedWordTrace_prod_smul]
  congr 1
  have hn : (kpInfinitePowerScale K (r + 1) n : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold kpInfinitePowerScale
    exact pow_ne_zero _ (Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _)).ne'
  rw [kpOrbitalWordScale, eq_div_iff hn, mul_comm]
  exact kpMatchedTraceScale_product (Nat.succ_lt_succ hr) h1 V hv s

end Langlands.KazhdanPatterson
