import Langlands.Covering.KazhdanPatterson.KPTraceLinearLevel
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionQInvariance
import Langlands.GroupScheme.GeneralLinearSmoothFunctions

/-! # Smoothness of the adelic linear tensor -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology Set Global kpTraceCentreCoordinates
open scoped Classical RestrictedProduct
open _root_.MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped NNReal Classical
open scoped _root_.CategoryTheory.MonObj
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "e" => adelicHomeomorph K (r+1)
variable (n : ℕ) [NeZero n] (v : Global.FinitePlace K)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "F₀" => FiniteAdelicGroupPoints K GLG
local notation "A₀" => AdelicGroupPoints K GLG

open Langlands.GeneralLinear
local notation "I₀" => InfiniteAdelicGL K (r+1)
local notation "V" => KTheory.NumberFieldPlace K

/-- Smoothness of the infinite factors after evaluation on the infinite adelic group. -/
def kpTraceLinearArchSmooth (u : ∀ w, (L) w → ℂ) : Prop :=
  ∀ w : NumberField.InfinitePlace K,
    (fun x : I₀ => u (.inr w) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) x)) ∈
      ArchimedeanGL.smoothFunctions K (r+1)

theorem kpTraceLinearArchSmooth.slices {u : ∀ w, (L) w → ℂ}
    (ha : kpTraceLinearArchSmooth u) (hu : ∀ᶠ w in cofinite, ∀ k ∈ (J) w, u w k = 1)
    (b : F₀) : functionInfiniteSlice K GLG (linearTensor Q u ∘ (e)) b ∈
      InfinitePlotSmoothFunctions K GLG := by
  apply (isPlotSmooth_iff_mem_smoothFunctions K (r+1) _).mpr
  let c := ∏ᶠ v : Global.FinitePlace K, u (.inl v) (kpAdelicGLEval (r+1) (.inl v) ((e) (ofFinite K GLG b)))
  let H := fun (w : NumberField.InfinitePlace K) (x : I₀) =>
    u (.inr w) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) x)
  have he (x : I₀) : functionInfiniteSlice K GLG (linearTensor Q u ∘ (e)) b
      ((infiniteHomeomorph K (r+1)).symm x) = c * ∏ w, H w x := by
    let a := (infiniteHomeomorph K (r+1)).symm x
    let z := (Q).symm ((e) (AdelicGroupPoints.pair K GLG a b))
    have hf : Function.HasFiniteMulSupport fun w => u w (z w) := by
      apply eventually_cofinite.mp
      filter_upwards [hu,z.eventually] with i h hi
      exact h _ hi
    have hz (w : V) : z w = kpAdelicGLEval (r+1) w (AdelicGL.ofInfinite K (r+1) x) *
        kpAdelicGLEval (r+1) w ((e) (ofFinite K GLG b)) := by
      have hp : AdelicGroupPoints.pair K GLG a b = ofInfinite K GLG a * ofFinite K GLG b := by
        rw [ofInfinite_eq_pair,ofFinite_eq_pair,AdelicGroupPoints.pair_mul,mul_one,one_mul]
      unfold z
      rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply, hp, map_mul, map_mul,
        adelicHomeomorph_ofInfinite, show infiniteHomeomorph K (r+1) a = x from
          ContinuousMulEquiv.apply_symm_apply _ _]
    change (∏ᶠ w, u w (z w)) = _
    rw [KPRankTwoGaussExpansion.finprod_sum_type _ hf,
      finprod_eq_prod_of_fintype (fun w : NumberField.InfinitePlace K => u (.inr w) (z (.inr w)))]
    congr 1
    · apply finprod_congr
      intro v
      rw [hz,kpAdelicGLEval_ofInfinite_inl,one_mul]
    · apply Finset.prod_congr rfl
      intro w _
      have h1 : kpAdelicGLEval (r+1) (.inr w) ((e) (ofFinite K GLG b)) = 1 := by
        rw [adelicHomeomorph_ofFinite, ← map_one (kpAdelicGLEval (r+1) (.inr w))]
        apply Units.ext
        ext i j
        change AdelicGL.infinite K (r+1) (AdelicGL.ofFinite K (r+1) (finiteHomeomorph K (r+1) b)) i j w =
          AdelicGL.infinite K (r+1) 1 i j w
        rw [AdelicGL.infinite_ofFinite,map_one]
      rw [hz,h1,mul_one,kpAdelicGLEval_ofInfinite_inr]
  simp_rw [he]
  exact (ArchimedeanGL.smoothFunctions K (r+1)).smul_mem c
    (prod_mem_archimedeanSmoothFunctions Finset.univ H fun w _ => ha w)

theorem kpTraceLinearArchSmooth.test {u : ∀ w, (L) w → ℂ}
    (ha : kpTraceLinearArchSmooth u) (hk : ∀ w, HasCompactSupport (u w))
    (hl : ∀ w : Global.FinitePlace K, IsLocallyConstant (u (.inl w)))
    (hu : ∀ᶠ w in cofinite, ∀ g, u w g = if g ∈ (J) w then 1 else 0)
    (hc : Continuous (linearTensor Q u)) (hK : HasCompactSupport (linearTensor Q u)) :
    IsAdelicTestFunction K GLG (linearTensor Q u ∘ (e)) := by
  obtain ⟨M,ho,hm⟩ := kpTrace_linearTensor_level n hk hl hu
  refine ⟨⟨hc.comp (e).continuous,ha.slices n ?_,M,ho,fun k h g => (hm k h g).1⟩,
    hK.comp_homeomorph (e).toHomeomorph,M,ho,fun k h g => (hm k h g).2⟩
  exact hu.mono fun w h k h' => (h k).trans (ite_eq_left h')

end Langlands.KazhdanPatterson
