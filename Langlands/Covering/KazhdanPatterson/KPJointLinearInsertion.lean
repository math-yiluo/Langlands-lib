import Langlands.Covering.KazhdanPatterson.KPJointCoverInsertion
import Langlands.Covering.KazhdanPatterson.KPJointSplitTest
import Langlands.Covering.KazhdanPatterson.KPTraceLinearWordIntegral

/-! # Ordered finite translations of the full joint ordinary test -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory BaseChange JacquetLanglands TraceFormula Global Filter KTheory
open AdelicBlockDeterminantCharacter kpTraceCentreCoordinates Automorphic CompletionPadic
open Correspondence Unramified KPSphericalCuspidalFamily GeneralLinearGroupPoints
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {V : Finset (FinitePlace K)}
  (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
  (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
  {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
local notation "Place" => KTheory.NumberFieldPlace K
local notation "A" => AdelicGL K 2
local notation "L" => fun w : Place => GeneralLinear 2 (placeCompletion K w)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) 2
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n 2
local notation "Letter" => {v // v ∉ V} × Fin 3 × Bool
local notation "X" => fun t : Letter => FiniteLocalGL K 2 t.1.val
local notation "ν" => fun t : Letter => sphericalHaar (padicField t.1.val) 1
local notation "i" => fun t : Letter => (Sum.inl t.1.val : Place)
local notation "p" => fun t : Letter => kpTraceLinearCoordinate (r := 1) t.1.val
local notation "b" => fun t : Letter => ⇑(kpTraceLinearLetter (r := 1) t)
local notation "e" => adelicHomeomorph K 2
local notation "j" => fun (t : Letter) (g : (X) t) => (e) (kpLinearPlaceMap K 1 t.1.val g)

/-- The finite factors of the ordinary test, extended by constant one at infinity. -/
def kpJointLinearWeights : ∀ w : Place, (L) w → ℂ
  | .inl v => f v
  | .inr _ => fun _ => 1

variable {f} in
theorem kpJointFiniteData.linear_weights (h : kpJointFiniteData C f u) :
    ∀ᶠ w : Place in cofinite, ∀ k ∈ (J) w, kpJointLinearWeights f w k = 1 := by
  have hall : ∀ᶠ w : Place in cofinite, ∀ v, w = Sum.inl v →
      ∀ g ∈ GeneralLinearGroup.integralSubgroup (Fin 2) (kpNumberFieldIntegralRings (.inl v)), f v g = 1 := by
    apply eventually_cofinite.mpr
    apply ((eventually_cofinite.mp h.2.2).image (Sum.inl : FinitePlace K → Place)).subset
    intro w hw
    by_contra hn
    apply hw
    rintro v rfl g hg
    by_contra hbad
    refine hn ⟨v,fun ht => hbad ?_,rfl⟩
    rw [ht.1 g (determinant_mem_unitSubgroup _ hg), ite_eq_left hg]
  filter_upwards [hall, eventually_adelicTameLinearLevel_eq (K := K) n 2] with w hw hl k hk
  rw [hl] at hk
  cases w with
  | inl v => exact hw v rfl k hk
  | inr _ => rfl

variable (n) in
theorem kpJointFullLinearTest.tensor :
    kpJointFullLinearTest a f = linearTensor Q (kpJointLinearWeights f) *
      (fun g : A => a fun v => kpAdelicGLEval 2 (.inr v) g) := by
  funext g
  obtain ⟨z,rfl⟩ := (Q).surjective g
  rw [kpJointFullLinearTest, Pi.mul_apply, linearTensor_apply, mul_comm]
  refine congrArg (· * _) ?_
  let t := fun w : Place => kpJointLinearWeights f w (z w)
  simp only [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  refine (finprod_mem_range (f := t) Sum.inl_injective).symm.trans ?_
  rw [finprod_mem_def]
  apply finprod_congr
  rintro (v | v)
  · exact Set.mulIndicator_of_mem (Set.mem_range_self v) _
  · simp [t,kpJointLinearWeights]

theorem kpJointLinearWeights.word (l : List Letter) :
    kpJointLinearWeights (kpJointWordLinear l f) = kpTraceLinearInsert (r := 1) l (kpJointLinearWeights f) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change kpJointLinearWeights (kpTraceInsertAt (Y := fun v => (L) (.inl v)) ((ν) t) t.1.val
      ((p) t) ((b) t) (kpJointWordLinear l f)) =
      kpTraceInsertAt (Y := L) ((ν) t) ((i) t) ((p) t) ((b) t) (kpTraceLinearInsert l (kpJointLinearWeights f))
    rw [← ih]
    funext w
    cases w with
    | inl v =>
      by_cases hv : v = t.1.val
      · subst v
        simp only [kpJointLinearWeights, kpTraceInsertAt, Function.update_self]
      · simp only [kpJointLinearWeights, kpTraceInsertAt, Function.update_of_ne hv,
          Function.update_of_ne (show (Sum.inl v : Place) ≠ .inl t.1.val from fun h => hv (Sum.inl.inj h))]
    | inr v => simp [kpJointLinearWeights, kpTraceInsertAt]

private theorem arch_invariant (t : Letter) (x : (X) t) (g : A) :
    a (fun v => kpAdelicGLEval 2 (.inr v) (((j) t x)⁻¹ * g)) = a (fun v => kpAdelicGLEval 2 (.inr v) g) := by
  refine congrArg a (funext fun v => ?_)
  dsimp only
  rw [map_mul, map_inv, ← kpTraceLinearCoordinate.single (r := 1) 1 t.1.val x,
    kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph, RestrictedProduct.mulSingle_eq_of_ne _ _ (by simp),
    inv_one, one_mul]

variable {f} in
theorem kpJointFiniteData.linear_word (h : kpJointFiniteData C f u) (l : List Letter) :
    kpJointFullLinearTest a (kpJointWordLinear l f) =
      kpTraceInsertWord («X» := X) ν j b l (kpJointFullLinearTest a f) := by
  rw [kpJointFullLinearTest.tensor n, kpJointFullLinearTest.tensor n, kpJointLinearWeights.word,
    kpTraceLinearInsert, kpTraceInsertWordAt.linear ν i p b Q h.linear_weights,
    show (fun t g => Q (RestrictedProduct.mulSingle J ((i) t) ((p) t g))) = j from
      funext fun t => funext fun g => kpTraceLinearCoordinate.single n t.1.val g]
  exact (kpTraceInsertWord.mul_invariant («X» := X) ν j b l _ _ (arch_invariant a)).symm

end Langlands.KazhdanPatterson
