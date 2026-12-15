import Langlands.Covering.KazhdanPatterson.KPTraceTailNormalization

/-! # Assembling restricted tensors with scaled units -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "P" => fun w => projection ((D).localCocycle w)
/-- The regularity, support and inverse kernel character conditions at one place. -/
def LocalTest (w : V) (f : (L) w → ℂ) (u : B w → ℂ) : Prop :=
  letI := C.topology
  Continuous f ∧ HasCompactSupport f ∧ Continuous u ∧ HasCompactSupport u ∧
    ∀ a x, u (inl ((D).localCocycle w) a * x) = (C.ε.val⁻¹ a : ℂ) * u x

theorem localTest_smul (w : V) (hw : w ∈ kpNumberFieldTamePlaces (K := K) n) (a b : ℂ) :
    C.LocalTest w (a • kpTraceLinearTailUnit w) (b • kpTraceTailUnit D C.ε.val w) := by
  let := C.topology
  cases w with
  | inr w => exact False.elim hw
  | inl v =>
    obtain ⟨hl,hlc⟩ := kpTraceLinearTailUnit_test (r := r+1) v
    obtain ⟨hb,hbc⟩ := C.tameUnit_test v hw
    refine ⟨continuous_const.smul hl.continuous, hlc.comp_left (mul_zero a),
      continuous_const.smul hb.continuous, hbc.comp_left (mul_zero b),?_⟩
    intro z x
    simp only [Pi.smul_apply, smul_eq_mul, kpTraceTailUnit_genuine]
    rw [mul_left_comm]

theorem tensorFactors_of_tail (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ)
    (h : ∀ w, C.LocalTest w (f w) (u w))
    (ht : ∀ᶠ w : V in cofinite, f w = kpTraceLinearTailUnit w ∧ u w = kpTraceTailUnit D C.ε.val w) :
    letI := C.topology
    kpTraceTensorFactors D C.ε.val f u := by
  let := C.topology
  refine ⟨fun w => (h w).1,fun w => (h w).2.1,?_,⟨fun w => (h w).2.2.2.2,?_⟩,
    fun w => (h w).2.2.1,fun w => (h w).2.2.2.1,?_⟩
  · filter_upwards [ht,eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with w hw he x
    rw [hw.1,he]
    rfl
  · filter_upwards [ht,eventually_kpNumberFieldTamePlaces (K := K) n] with w hw he x hx
    rw [hw.2]
    exact kpTraceTailUnit_on_level D C.ε.val w he x hx
  · filter_upwards [ht,eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with w hw he x hx
    rw [hw.2] at hx
    rw [he]
    exact by_contra fun hn => hx (ite_eq_right hn)

/-- Outside a finite set use the two prescribed rescalings. At the selected
places the local test hypotheses suffice for the restricted tensor conditions. -/
theorem TensorAverages.assemble [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.TensorAverages m p ξ η) [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    [∀ w, (m w).IsHaarMeasure] (S : Finset V)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ)
    (hs : ∀ w ∈ S, C.LocalTest w (f w) (u w))
    (ht : ∀ w ∉ S, w ∈ kpNumberFieldTamePlaces (K := K) n ∧
      f w = (kpTraceUnitScale (m w) ((I) w) : ℂ) • kpTraceLinearTailUnit w ∧
      u w = (kpTraceUnitScale (p w) (((I) w).comap (P w)) : ℂ) • kpTraceTailUnit D C.ε.val w) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    kpTraceTensorFactors D C.ε.val f u := by
  let := C.topology
  let := C.group
  intro _ _
  apply C.tensorFactors_of_tail f u
  · intro w
    by_cases hw : w ∈ S
    · exact hs w hw
    obtain ⟨hv,hf,hu⟩ := ht w hw
    rw [hf,hu]
    exact C.localTest_smul w hv _ _
  · filter_upwards [S.eventually_cofinite_notMem,h.unramified C] with w hw hn
    obtain ⟨_,hf,hu⟩ := ht w hw
    rw [hf,hu,hn.2.2.1,hn.2.2.2]
    simp

end KPTraceCoverData
end Langlands.KazhdanPatterson
