import Langlands.Covering.KazhdanPatterson.KPTraceLinearCompression
import Langlands.Covering.KazhdanPatterson.KPTraceLinearRegularity

/-! # The ordinary adelic tensor in the coordinates of the restricted trace -/
noncomputable section
set_option autoImplicit false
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

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "e" => adelicHomeomorph K (r+1)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)

/-- The finite field isomorphisms from the group-scheme coordinates to the
coordinates used by the local cocycles. -/
def kpTraceCompletion (v : Global.FinitePlace K) :
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion :=
  (adicComparison v).symm

theorem kpTraceCompletion.continuous (v : Global.FinitePlace K) :
    Continuous (kpTraceCompletion v) ∧ Continuous (kpTraceCompletion v).symm :=
  ⟨continuous_adicComparison_symm v, continuous_adicComparison v⟩

local notation "u" => kpTraceCompletion (K := K)
local notation "hu" => kpTraceCompletion.continuous (K := K)
local notation "E" => fun v : Global.FinitePlace K => kpLinearCompletionChart v ((u) v)
  (And.left ((hu) v)) (And.right ((hu) v)) r

theorem kpTraceCompletion.finite (v : Global.FinitePlace K) (x : AdelicGroupPoints K GLG) :
    kpAdelicGLEval (r+1) (.inl v) ((e) x) = (E) v (atPlace K GLG (.inr v) x) := by
  have h : Matrix.GeneralLinearGroup.map (adeleProjection K (.inr v)).toRingHom ((e) x) =
      localGLEquiv K (r+1) (.inr v) (atPlace K GLG (.inr v) x) :=
    (GroupScheme.GeneralLinear.affinePointsEquiv_naturality (n := Fin (r+1))
      (R := CommRingCat.of K) (CommAlgCat.ofHom (adeleProjection K (.inr v))) x).symm
  change _ = Matrix.GeneralLinearGroup.map ((u) v).toRingHom
    (localGLEquiv K (r+1) (.inr v) (atPlace K GLG (.inr v) x))
  rw [← h]
  exact Units.ext (Matrix.ext fun _ _ => rfl)

theorem kpTraceCompletion.integral (v : Global.FinitePlace K) (y : PlaceGroupPoints K GLG (.inr v)) :
    (E) v y ∈ (I) (.inl v) ↔ y ∈ integralOpenSubgroup K r v := by
  have h (a : FiniteCompletion K v) : (u) v a ∈ O (.inl v) ↔ a ∈ v.adicCompletionIntegers K := by
    rw [mem_kpNumberFieldIntegralRings_iff_norm, ← adicComparison_mem_integers_iff]
    exact iff_of_eq (congrArg (fun z => z ∈ v.adicCompletionIntegers K)
      ((adicComparison v).apply_symm_apply a))
  let z := localGLEquiv K (r+1) (.inr v) y
  exact and_congr (forall_congr' fun i => forall_congr' fun j => h (z i j))
    (forall_congr' fun i => forall_congr' fun j => h (z⁻¹ i j))

theorem kpTraceCompletion.infinite (w : NumberField.InfinitePlace K) (x : AdelicGroupPoints K GLG) :
    kpAdelicGLEval (r+1) (.inr w) ((e) x) = Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w)
      (infiniteHomeomorph K (r+1) (AdelicGroupPoints.infinite K GLG x)) := by
  rw [infiniteHomeomorph_infinite]
  exact Units.ext (Matrix.ext fun _ _ => rfl)

private theorem scaled_restricted_product {α τ : Type} [Fintype τ] (V : Finset α)
    (a b : α → ℂ) (P : α → Prop) (F : α ⊕ τ → ℂ)
    (ha : ∀ᶠ i in cofinite, a i = 1) (hP : ∀ᶠ i in cofinite, P i)
    (hi : ∀ i ∈ V, F (.inl i) = a i * b i)
    (ho : ∀ i ∉ V, F (.inl i) = a i * (if P i then 1 else 0)) :
    (∏ᶠ i, F i) = (∏ᶠ i, a i) *
      (if ∀ i ∉ V, P i then (∏ j, F (.inr j)) * ∏ i ∈ V, b i else 0) := by
  have ht : Function.HasFiniteMulSupport fun i => F (.inl i) := by
    apply eventually_cofinite.mp
    filter_upwards [ha,hP,V.finite_toSet.compl_mem_cofinite] with i hai hpi hiV
    rw [ho i hiV, hai, ite_eq_left hpi, one_mul]
  have hF : Function.HasFiniteMulSupport F := by
    refine ((ht.image Sum.inl).union (Set.finite_range Sum.inr)).subset ?_
    rintro (i | j) h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  rw [KPRankTwoGaussExpansion.finprod_sum_type F hF,
    finprod_eq_prod_of_fintype (fun j => F (.inr j))]
  split_ifs with h
  · let B := fun i => if i ∈ V then b i else 1
    have hs : Function.mulSupport B ⊆ (V : Set α) := by
      intro i h'
      exact of_not_not fun hn => h' (ite_eq_right hn)
    have he : (fun i => F (.inl i)) = fun i => a i * B i := by
      funext i
      by_cases hv : i ∈ V
      · rw [hi i hv, show B i = b i from ite_eq_left hv]
      · rw [ho i hv, ite_eq_left (h i hv), show B i = 1 from ite_eq_right hv]
    rw [he, finprod_mul_distrib (eventually_cofinite.mp ha) (V.finite_toSet.subset hs),
      finprod_eq_prod_of_mulSupport_subset B hs,
      Finset.prod_congr rfl (show ∀ i ∈ V, B i = b i from fun _ hv => ite_eq_left hv)]
    ac_rfl
  · push Not at h
    obtain ⟨i, hiV, hp⟩ := h
    rw [finprod_eq_zero _ i (by rw [ho i hiV, ite_eq_right hp, mul_zero]) ht, zero_mul, mul_zero]

open kpTraceCentreCoordinates GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option hygiene false in
local notation "M" => fun v : Global.FinitePlace K => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
private local instance (v : Global.FinitePlace K) : T2Space (M v) := LocalFieldTopology.generalLinear_t2Space _ _
private local instance (v : Global.FinitePlace K) : LocallyCompactSpace (M v) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance (v : Global.FinitePlace K) : TotallyDisconnectedSpace (M v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
private local instance (v : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r v

variable (n : ℕ) [NeZero n] (V : Finset (Global.FinitePlace K))
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)

/-- Pull a scaled product back to the group-scheme points. The finite multipliers
include the normalizations of the unramified units outside the displayed set. -/
theorem kpTraceCompletion.tensor (F : ∀ w, (L) w → ℂ) (a : Global.FinitePlace K → ℂ)
    (g : SmoothCompactKernel K (r+1)) (f : ∀ v : V, SchwartzBruhat (M v.val))
    (ha : ∀ᶠ v in cofinite, a v = 1)
    (hi : ∀ v : V, ∀ y : (M) v.val, F (.inl v.val) y = a v.val * f v y)
    (ho : ∀ v ∉ V, F (.inl v) = a v • kpTraceLinearTailUnit (.inl v))
    (hg : ∀ y, g.val.val y = ∏ w : NumberField.InfinitePlace K,
      F (.inr w) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) y)) :
    linearTensor Q F ∘ (e) = (∏ᶠ v, a v) • kpLinearRestrictedTest V g (kpLinearCompletionTests u hu V f) := by
  funext x
  let z := (Q).symm ((e) x)
  let b := fun v => kpLinearCompletionTests u hu V f v (atPlace K GLG (.inr v) x)
  let P := fun v => atPlace K GLG (.inr v) x ∈ integralOpenSubgroup K r v
  have hz (v : Global.FinitePlace K) : z (.inl v) = (E) v (atPlace K GLG (.inr v) x) := by
    unfold z
    rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply, kpTraceCompletion.finite]
  have h₁ (v) (hv : v ∈ V) : F (.inl v) (z (.inl v)) = a v * b v := by
    rw [hz, hi ⟨v,hv⟩]
    unfold b kpLinearCompletionTests
    rw [dite_eq_left hv]
    rfl
  have h₂ (v) (hv : v ∉ V) : F (.inl v) (z (.inl v)) = a v * (if P v then 1 else 0) := by
    rw [ho v hv, Pi.smul_apply, smul_eq_mul, hz]
    unfold kpTraceLinearTailUnit
    congr 1
    exact congrArg (fun p : Prop => if p then (1 : ℂ) else 0) (propext (kpTraceCompletion.integral v _))
  have h₃ : (∏ w : NumberField.InfinitePlace K, F (.inr w) (z (.inr w))) =
      g.val.val (infiniteHomeomorph K (r+1) (AdelicGroupPoints.infinite K GLG x)) := by
    rw [hg]
    apply Finset.prod_congr rfl
    intro w _
    unfold z
    rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply, kpTraceCompletion.infinite]
  change (∏ᶠ w, F w (z w)) = _
  rw [scaled_restricted_product V a b P (fun w => F w (z w)) ha
    (eventually_mem_integralOpenSubgroup K r x) h₁ h₂, h₃,
    Pi.smul_apply, smul_eq_mul, kpLinearRestrictedTest, restrictedAdelicTest, Set.indicator_apply]
  rfl

end Langlands.KazhdanPatterson
