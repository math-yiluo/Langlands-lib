import Langlands.Covering.KazhdanPatterson.KPTracePrescribedMeasures
import Langlands.Covering.KazhdanPatterson.KPTraceLinearDistribution

/-! # Unit factors outside the prescribed finite set -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open scoped ENNReal NNReal
namespace KPTraceCoverData
open private localPrescription exists_localPrescription from Langlands.Covering.KazhdanPatterson.KPTracePrescribedMeasures
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open GeneralLinear.Iwasawa
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "σ" => (D).localCocycle
local notation "q₀" => n / kpCenterDegree (r+1) n c

variable (S₀ : Finset (Global.FinitePlace K)) (d : ∀ v : S₀, C.Component v.val)

/-- The normalized central volumes remove the two unit scalars at every
finite place outside the given set. -/
def UnitMass [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w))) : Prop :=
  ∀ v : Global.FinitePlace K, v ∉ S₀ →
    kpTraceUnitScale (m (.inl v)) (I (.inl v)) = 1 ∧
    kpTraceUnitScale (p (.inl v)) ((I (.inl v)).comap (projection (σ (.inl v)))) = 1

theorem UnitMass.linear [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    (h : C.UnitMass S₀ m p) : (∏ᶠ v, kpTraceLinearMultipliers S₀ m (fun _ => 1) v) = 1 := by
  apply finprod_eq_one_of_forall_eq_one
  intro v
  unfold kpTraceLinearMultipliers
  split
  · simp
  · rename_i hv
    rw [(h v hv).1]
    simp

variable [IsTotallyComplex K]

/-- Simultaneous local prescriptions with the two unit factors fixed on the entire complement. -/
def UnitMassStatement : Prop :=
  ∀ [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))], 0 < r →
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))],
    ∃ (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w))),
      (∀ w, (m w).IsHaarMeasure) ∧ (∀ w, (p w).IsHaarMeasure) ∧
      C.PrescribedMeasures S₀ d m p ∧ C.UnitMass S₀ m p ∧ C.ProjectedMeasures m p

theorem unitMass : C.UnitMassStatement S₀ d := by
  let := C.topology
  let := C.group
  intro ms ps _ hr _
  choose m p hm hp hpr h using exists_localPrescription C S₀ d hr
  refine ⟨m,p,hm,hp,⟨?_,fun v => h (.inr v)⟩,?_,hpr,?_⟩
  · intro v
    have hu := h (.inl v.val)
    simp only [localPrescription, dite_eq_left v.property] at hu
    exact hu
  · intro v hv
    have hu := h (.inl v)
    simp only [localPrescription, dite_eq_right hv] at hu
    change (m (.inl v) {z | z.val ∈ I (.inl v)}).toNNReal⁻¹ = 1 ∧
      (p (.inl v) {z | projection (σ (.inl v)) z.val ∈ I (.inl v)}).toNNReal⁻¹ = 1
    simp only [hu.1, hu.2, ENNReal.toNNReal_one, inv_one, and_self]
  have harch : ∀ᶠ w : V in cofinite, w ∉ Set.range Sum.inr := (Set.finite_range _).compl_mem_cofinite
  have hS : ∀ᶠ w : V in cofinite, w ∉ Sum.inl '' (S₀ : Set (Global.FinitePlace K)) :=
    (S₀.finite_toSet.image Sum.inl).compl_mem_cofinite
  filter_upwards [harch,hS,eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with w hw hs hJ
  rw [hJ]
  cases w with
  | inr v => exact (hw ⟨v,rfl⟩).elim
  | inl v =>
    have hv : v ∉ S₀ := fun hv => hs ⟨v,hv,rfl⟩
    have hu := h (.inl v)
    simp only [localPrescription,dite_eq_right hv] at hu
    refine ⟨hu.1,hu.2,central_pow_integral v _ ?_⟩
    intro hq
    have he := Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)
    rw [hq,mul_zero] at he
    exact NeZero.ne n he.symm

end KPTraceCoverData
end Langlands.KazhdanPatterson
