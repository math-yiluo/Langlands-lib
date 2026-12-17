import Langlands.Covering.KazhdanPatterson.KPFixedCentreAdelicDetection
import Langlands.Covering.KazhdanPatterson.KPTraceStandardCoordinate
import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport

/-! # Ordinary source tensors in the coordinates of the restricted trace formula -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open kpTraceCentreCoordinates
open Filter Global Automorphic CompletionPadic NumberField IsDedekindDomain
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints GeneralLinearLocalChart
open ArchimedeanGL HarmonicAnalysis GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open scoped _root_.CategoryTheory.MonObj Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => Global.FinitePlace K
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "A" => AdelicGroupPoints K GLG
local notation "e" => adelicHomeomorph K (r+1)
local notation "U" => integralOpenSubgroup K r
local notation "M" => fun v : P => PlaceGroupPoints K GLG (.inr v)
private local instance (v : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r v
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Factorization of a smooth compact kernel over the infinite places. -/
def RealizesKPSourceKernel (fArch : ∀ w : V, (L) w → ℂ) (g : SmoothCompactKernel K (r+1)) : Prop :=
  ∀ x : InfiniteAdelicGL K (r+1),
    (∏ v : I, fArch (.inr v) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)) = g.val.val x

namespace RealizesKPSourceKernel

variable (n : ℕ) [NeZero n]
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "j" => fun v : P => kpLinearCompletionChart v (adicComparison v).symm
  (continuous_adicComparison_symm v) (continuous_adicComparison v) r

private theorem finite_coordinate (x : A) (v : P) :
    ((Q).symm ((e) x)) (.inl v) = (j) v (atPlace K GLG (.inr v) x) := by
  rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply]
  have he : kpAdelicGLEval (r+1) (.inl v) ((e) x) =
      Matrix.GeneralLinearGroup.map (adicComparison v).symm.toRingHom
        (GlobalizationTensor.finiteComponent K (r+1) v ((e) x)) :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  rw [he,GlobalizationTensor.finiteComponent_adelicHomeomorph]
  rfl

private theorem finite_unit (x : A) (v : P) :
    kpTraceLinearTailUnit (.inl v) (((Q).symm ((e) x)) (.inl v)) =
      if atPlace K GLG (.inr v) x ∈ U v then 1 else 0 := by
  rw [finite_coordinate]
  change (if (j) v (atPlace K GLG (.inr v) x) ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1))
    (kpNumberFieldIntegralRings (K := K) (.inl v)) then (1 : ℂ) else 0) = _
  rw [kpNumberFieldIntegralRings_finite_eq v]
  have h := kpTraceStandardCoordinate.level v (r := r) (localChart K r v (atPlace K GLG (.inr v) x))
  exact if_congr (h.trans (GeneralLinearLocalChart.mem_glIntegralSubgroup_iff K r v _).symm) rfl rfl

private theorem infinite_coordinate (x : A) (v : I) :
    ((Q).symm ((e) x)) (.inr v) = Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v)
      (infiniteHomeomorph K (r+1) (infinite K GLG x)) := by
  rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply, infiniteHomeomorph_infinite]
  exact Units.ext (Matrix.ext fun _ _ => rfl)

variable {fArch : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ} {g : SmoothCompactKernel K (r+1)}

/-- Any restricted test with this infinite kernel can be written as a source tensor.
There is no change of Haar measure in this pointwise equality. -/
theorem restricted (h : RealizesKPSourceKernel fArch g) (Y : Finset P)
    (f : ∀ v : P, SchwartzBruhat ((M) v)) :
    ∃ a : ∀ v : Y, SchwartzBruhat ((G) v.val),
      linearTensor Q (kpSourceFamily fArch Y a) ∘ (e) = kpLinearRestrictedTest Y g f := by
  let a (v : Y) := Hecke.TestFunction.pullback ((j) v.val).symm.toHomeomorph (f v.val)
  refine ⟨a,?_⟩
  funext x
  let z := (Q).symm ((e) x)
  let u := fun w : V => kpSourceFamily fArch Y a w (z w)
  have hoff (v : P) (hv : v ∉ Y) : u (.inl v) = if atPlace K GLG (.inr v) x ∈ U v then 1 else 0 := by
    unfold u
    rw [kpSourceFamily_off fArch a v hv]
    exact finite_unit n x v
  have hon (v : P) (hv : v ∈ Y) : u (.inl v) = f v (atPlace K GLG (.inr v) x) := by
    unfold u z
    rw [kpSourceFamily_on fArch a v hv,finite_coordinate]
    exact congrArg (f v).val (((j) v).symm_apply_apply _)
  have hf : Function.HasFiniteMulSupport (fun v : P => u (.inl v)) := by
    apply eventually_cofinite.mp
    filter_upwards [Y.finite_toSet.compl_mem_cofinite,eventually_mem_integralOpenSubgroup K r x] with v hv hx
    rw [hoff v hv,ite_eq_left hx]
  have hs : Function.HasFiniteMulSupport u := by
    apply (hf.image Sum.inl |>.union (Set.finite_range (Sum.inr : I → V))).subset
    rintro (v | w) hv
    · exact Or.inl ⟨v,hv,rfl⟩
    · exact Or.inr ⟨w,rfl⟩
  have hi : (∏ v : I, u (.inr v)) = g.val.val (infiniteHomeomorph K (r+1) (infinite K GLG x)) := by
    rw [← h]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact congrArg (fArch (.inr v)) (infinite_coordinate n x v)
  change (∏ᶠ w, u w) = _
  rw [KPRankTwoGaussExpansion.finprod_sum_type _ hs,
    finprod_eq_prod_of_fintype (fun v : I => u (.inr v)),hi,mul_comm]
  simp only [kpLinearRestrictedTest, restrictedAdelicTest, Set.indicator_apply,Set.mem_ofPred_eq]
  split
  · next hx =>
      congr 1
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := Y) (by
        intro v hv
        by_contra hno
        exact hv ((hoff v hno).trans (ite_eq_left (hx v hno))))]
      exact Finset.prod_congr rfl hon
  · next hx =>
      push Not at hx
      obtain ⟨v,hv,hn⟩ := hx
      have hzero : u (.inl v) = 0 := (hoff v hv).trans (ite_eq_right hn)
      have hm : v ∈ hf.toFinset := hf.mem_toFinset.mpr (show u (.inl v) ≠ 1 by rw [hzero]; exact zero_ne_one)
      rw [finprod_eq_prod _ hf,Finset.prod_eq_zero hm hzero,mul_zero]

end RealizesKPSourceKernel
end Langlands.KazhdanPatterson
