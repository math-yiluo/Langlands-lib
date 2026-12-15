import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine
import Langlands.Covering.KazhdanPatterson.KPTraceTensorUnit
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # Local constancy and support of the tame tensor units -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open Filter Global KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem finite_sheets {Y A : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [Finite A] (U : Subgroup Y) (ho : IsOpen (U : Set Y)) (hc : IsCompact (U : Set Y))
    (i : A → Y) (f : Y → ℂ) (d : A → ℂ) (hd : ∀ a x, x ∈ U → f (i a * x) = d a)
    (hs : ∀ y, f y ≠ 0 → ∃ a, (i a)⁻¹ * y ∈ U) : IsLocallyConstant f ∧ HasCompactSupport f := by
  let S (a : A) := (fun y => (i a)⁻¹ * y) ⁻¹' (U : Set Y)
  have he (a : A) (y : Y) (hy : y ∈ S a) : f y = d a := by
    simpa using hd a _ hy
  have hk : IsCompact (⋃ a, S a) := by
    apply isCompact_iUnion
    intro a
    exact (Homeomorph.mulLeft (i a)⁻¹).isProperMap.isCompact_preimage hc
  have hsub : Function.support f ⊆ ⋃ a, S a := fun y hy => Set.mem_iUnion.mpr (hs y hy)
  refine ⟨(IsLocallyConstant.iff_exists_open _).mpr fun y => ?_,
    HasCompactSupport.of_support_subset_isCompact hk hsub⟩
  by_cases hy : y ∈ ⋃ a, S a
  · obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
    exact ⟨S a, ho.preimage (continuous_const.mul continuous_id), ha,
      fun x hx => (he a x hx).trans (he a y ha).symm⟩
  · have hz (x : Y) (hx : x ∉ ⋃ a, S a) : f x = 0 := by_contra fun hn => hx (hsub hn)
    exact ⟨_,hk.isClosed.isOpen_compl,hy,fun x hx => (hz x hx).trans (hz y hy).symm⟩

variable {K : Type} [Field K] [NumberField K] {r n : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (O w)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r

theorem kpTraceLinearTailUnit_test (v : HeightOneSpectrum (𝓞 K)) :
    IsLocallyConstant (kpTraceLinearTailUnit (r := r) (.inl v)) ∧
      HasCompactSupport (kpTraceLinearTailUnit (r := r) (.inl v)) := by
  let w : V := .inl v
  have : T2Space (KTheory.placeCompletion K w) := inferInstanceAs (T2Space (HeightOneSpectrum.adicAbv K v).Completion)
  have := (kpTrace_place_topology K r w).1
  have ho : IsOpen ((I) w : Set ((L) w)) := GeneralLinearGroup.isOpen_integralSubgroup _ _
    (isOpen_kpNumberFieldIntegralRings w)
  have hc : IsCompact ((I) w : Set ((L) w)) := GeneralLinearGroup.isCompact_integralSubgroup _ _
    (isCompact_kpNumberFieldIntegralRings_inl v)
  apply finite_sheets _ ho hc (fun _ : Unit => 1) _ (fun _ => 1)
  · intro _ x hx
    rw [one_mul]
    exact ite_eq_left hx
  · intro y hy
    refine ⟨(),?_⟩
    rw [inv_one,one_mul]
    exact by_contra fun hn => hy (ite_eq_right hn)

section Cover
variable {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "E" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)

/-- Conditions on a pair of local families for the adelic tensor formula. -/
def kpTraceTensorFactors [∀ w, TopologicalSpace (D.localCocycle w).Extension]
    (ε : A →* ℂˣ) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, E w → ℂ) : Prop :=
  (∀ w, Continuous (f w)) ∧ (∀ w, HasCompactSupport (f w)) ∧
  (∀ᶠ w in Filter.cofinite, ∀ x, f w x = if x ∈ J w then 1 else 0) ∧
  D.IsGenuineLocalFactors ε⁻¹ u ∧ (∀ w, Continuous (u w)) ∧ (∀ w, HasCompactSupport (u w)) ∧
  (∀ᶠ w in Filter.cofinite, ∀ x, u w x ≠ 0 → x.right ∈ J w)

theorem kpTraceTailUnit_genuine (ε : A →* ℂˣ) (w : V) (a : A) (x : E w) :
    kpTraceTailUnit D ε w (inl (D.localCocycle w) a * x) =
      (ε⁻¹ a : ℂ) * kpTraceTailUnit D ε w x := by
  have he : inl (D.localCocycle w) a * x = (⟨a * x.left, x.right⟩ : E w) := by
    conv_lhs => rw [← inl_mul_sectionMap _ x, ← mul_assoc, ← map_mul]
    exact inl_mul_sectionMap _ (⟨a * x.left, x.right⟩ : E w)
  rw [he]
  simp only [kpTraceTailUnit, map_mul, mul_inv, Units.val_mul, MonoidHom.inv_apply]
  split <;> simp

theorem kpTraceTailUnit_on_level (ε : A →* ℂˣ) (w : V) (hw : w ∈ kpNumberFieldTamePlaces (K := K) n)
    (x : E w) (hx : x ∈ D.liftedLevel w) : kpTraceTailUnit D ε w x = 1 := by
  have he : J w = (I) w := ite_eq_left hw
  rw [D.mem_liftedLevel_iff,he] at hx
  rw [kpTraceTailUnit, ite_eq_left hx.2, hx.1, map_one, inv_one, Units.val_one]

theorem kpTraceTailUnit_test [Finite A] (ε : A →* ℂˣ) (w : V)
    (hw : w ∈ kpNumberFieldTamePlaces (K := K) n)
    [TopologicalSpace (E w)] [IsTopologicalGroup (E w)] [T2Space (E w)]
    (ho : IsOpen (D.liftedLevel w : Set (E w))) (hc : IsCompact (D.liftedLevel w : Set (E w))) :
    IsLocallyConstant (kpTraceTailUnit D ε w) ∧ HasCompactSupport (kpTraceTailUnit D ε w) := by
  apply finite_sheets _ ho hc (inl (D.localCocycle w)) _ (fun a => (ε⁻¹ a : ℂ))
  · intro a x hx
    rw [kpTraceTailUnit_genuine,kpTraceTailUnit_on_level D ε w hw x hx,mul_one]
  · intro y hy
    have he : J w = (I) w := ite_eq_left hw
    have hi : y.right ∈ (I) w := by_contra fun hn => hy (ite_eq_right hn)
    have heq : (inl (D.localCocycle w) y.left)⁻¹ * y = sectionMap (D.localCocycle w) y.right :=
      inv_mul_eq_iff_eq_mul.mpr (inl_mul_sectionMap _ y).symm
    refine ⟨y.left,?_⟩
    rw [heq,D.mem_liftedLevel_iff,he]
    exact ⟨rfl,hi⟩
end Cover

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "B" => (C.datum.localCocycle w).Extension

theorem tameLevel_compact_open (hv : w ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    IsCompact (C.datum.liftedLevel w : Set B) ∧ IsOpen (C.datum.liftedLevel w : Set B) := by
  let := C.topology
  let S := C.tameSplit v hv
  let := S.topology
  let e := C.traceLocalHomeomorph v S
  let U := kpLiftOpenSubgroup _ S
  have he : (C.datum.liftedLevel w : Set B) = e ⁻¹' (U : Set _) := by
    ext x
    obtain ⟨y,rfl⟩ := (C.traceLocalEquiv v).surjective x
    change C.traceLocalEquiv v y ∈ C.datum.liftedLevel w ↔
      (C.traceLocalEquiv v).symm (C.traceLocalEquiv v y) ∈ S.lift.range
    rw [MulEquiv.symm_apply_apply]
    exact C.traceLocalEquiv_level v hv y
  rw [he]
  exact ⟨e.toHomeomorph.isProperMap.isCompact_preimage
    (isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)), U.isOpen.preimage e.continuous⟩

theorem tameUnit_test (hv : w ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    IsLocallyConstant (kpTraceTailUnit C.datum C.ε.val w) ∧
      HasCompactSupport (kpTraceTailUnit C.datum C.ε.val w) := by
  let := C.topology
  let := C.group
  have := (C.tensorTopology (Nat.succ_ne_zero r)).2.2.2.1 w
  obtain ⟨hc,ho⟩ := C.tameLevel_compact_open v hv
  exact kpTraceTailUnit_test C.datum C.ε.val w hv ho hc

/-- Use zero at the exceptional places to obtain an admissible family agreeing
with the two units at all tame places. -/
theorem exists_tame_tensor :
    letI := C.topology
    ∃ (f : ∀ v : V, GeneralLinear (r+1) (KTheory.placeCompletion K v) → ℂ)
      (u : ∀ v : V, (C.datum.localCocycle v).Extension → ℂ),
      kpTraceTensorFactors C.datum C.ε.val f u ∧ ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
        f v = kpTraceLinearTailUnit v ∧ u v = kpTraceTailUnit C.datum C.ε.val v := by
  let := C.topology
  let T := kpNumberFieldTamePlaces (K := K) n
  let f (i : V) := if i ∈ T then kpTraceLinearTailUnit (r := r+1) i else 0
  let u (i : V) := if i ∈ T then kpTraceTailUnit C.datum C.ε.val i else 0
  have h (i : V) : Continuous (f i) ∧ HasCompactSupport (f i) ∧
      Continuous (u i) ∧ HasCompactSupport (u i) := by
    by_cases hi : i ∈ T
    · rw [show f i = kpTraceLinearTailUnit i from ite_eq_left hi,
        show u i = kpTraceTailUnit C.datum C.ε.val i from ite_eq_left hi]
      cases i with
      | inr i => exact False.elim hi
      | inl i =>
        obtain ⟨hl,hlc⟩ := kpTraceLinearTailUnit_test (r := r+1) i
        obtain ⟨hb,hbc⟩ := C.tameUnit_test i hi
        exact ⟨hl.continuous,hlc,hb.continuous,hbc⟩
    · simp [f,u,hi,continuous_zero,HasCompactSupport.zero]
  refine ⟨f,u,⟨fun i => (h i).1,fun i => (h i).2.1,?_,⟨?_,?_⟩,
    fun i => (h i).2.2.1,fun i => (h i).2.2.2,?_⟩,fun i hi => by simp [f,u,T,hi]⟩
  · filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n,
      eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with i hi he x
    rw [show f i = kpTraceLinearTailUnit i from ite_eq_left hi, he]
    rfl
  · intro i a x
    by_cases hi : i ∈ T
    · rw [show u i = kpTraceTailUnit C.datum C.ε.val i from ite_eq_left hi]
      exact kpTraceTailUnit_genuine _ _ _ a x
    · simp [u,hi]
  · filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n] with i hi x hx
    rw [show u i = kpTraceTailUnit C.datum C.ε.val i from ite_eq_left hi]
    exact kpTraceTailUnit_on_level _ _ _ hi x hx
  · filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n,
      eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with i hi he x hx
    rw [show u i = kpTraceTailUnit C.datum C.ε.val i from ite_eq_left hi] at hx
    rw [he]
    exact by_contra fun hn => hx (ite_eq_right hn)

end KPTraceCoverData
end Langlands.KazhdanPatterson
