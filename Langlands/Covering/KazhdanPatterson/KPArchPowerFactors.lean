import Langlands.Covering.KazhdanPatterson.KPArchComplexInput
import Langlands.Covering.KazhdanPatterson.KPArchCoverPowers
import Langlands.Covering.KazhdanPatterson.KPArchLinearPowers
import Langlands.Covering.KazhdanPatterson.KPTraceLinearSmooth
import Langlands.Covering.KazhdanPatterson.KPTraceTensorAssembly

/-! # Archimedean power factors in the trace formula -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global ComplexPlace
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
local notation "I" => NumberField.InfinitePlace K
local notation "V" => KTheory.NumberFieldPlace K

section Factors
variable (C : KPTraceCoverData hζ r c)
  [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (μ : Measure (GeneralLinear r ℂ)) [IsHaarMeasure μ] (R : NumberField.InfinitePlace K → ℝ) (j : ℕ)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "E" => fun w => (C.datum.localCocycle w).Extension
variable (f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K w) → ℂ)
  (u : ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ)

/-- Prescribe only the infinite factors of a pair of tensors. -/
def HasArchPowerFactors : Prop :=
  (∀ v : I, f (.inr v) = linearPower (IsTotallyComplex.isComplex v) μ n (R v) j) ∧
  (∀ v : I, u (.inr v) = coverPower (IsTotallyComplex.isComplex v) C μ (R v) j)

namespace HasArchPowerFactors

/-- The power factors may be adjoined to any given finite factors. -/
theorem extend (l : ∀ v : Global.FinitePlace K, (L) (.inl v) → ℂ)
    (t : ∀ v : Global.FinitePlace K, (E) (.inl v) → ℂ) :
    ∃ (g : ∀ w : V, (L) w → ℂ) (s : ∀ w : V, (E) w → ℂ),
      HasArchPowerFactors C μ R j g s ∧ (∀ v, g (.inl v) = l v) ∧ (∀ v, s (.inl v) = t v) := by
  refine ⟨Sum.rec l (fun v => linearPower (IsTotallyComplex.isComplex v) μ n (R v) j),
    Sum.rec t (fun v => coverPower (IsTotallyComplex.isComplex v) C μ (R v) j),
    ⟨fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

variable {C μ R j f u}

theorem infiniteMatch (h : HasArchPowerFactors C μ R j f u) : kpTraceInfiniteMatch C f u := by
  apply kpTraceInfiniteMatch.of_trivial_sign C f u (Or.inr inferInstance)
  intro x hx v
  rw [h.1 v, h.2 v]
  exact powers_match (IsTotallyComplex.isComplex v) C μ (R v) j x hx.isRegularSemisimple

theorem linearTensor (h : HasArchPowerFactors C μ R j f u) (x : InfiniteAdelicGL K r) :
    (∏ v : I, f (.inr v) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)) =
      archLinearPower μ n R j x :=
  Finset.prod_congr rfl fun v _ => congrFun (h.1 v) _

theorem coverTensor (h : HasArchPowerFactors C μ R j f u) :
    kpArchTensor C.datum C.ε.val⁻¹ (fun v => u (.inr v)) = archCoverPower C μ R j :=
  congrArg (kpArchTensor C.datum C.ε.val⁻¹) (funext h.2)

theorem input (h : HasArchPowerFactors C μ R j f u) (v : I) :
    letI := C.topology
    kpTraceInputAt C.datum C.ε.val (.inr v) (u (.inr v)) := by
  rw [h.2 v]
  exact coverPower_input (IsTotallyComplex.isComplex v) C μ (R v) j

theorem smooth (h : HasArchPowerFactors C μ R j f u) :
    letI := C.topology
    (∀ v : Global.FinitePlace K, IsLocallyConstant (u (.inl v))) → kpTraceSmoothFactors C.datum u := by
  let := C.topology
  exact fun hl => ⟨hl, fun v => (h.input v).1⟩

/-- A successor index provides two smooth factors and a nonzero convolution scalar. -/
theorem convolution (h : HasArchPowerFactors C μ R (j+1) f u)
    [∀ w : V, MeasurableSpace ((E) w)] (m : ∀ w : V, Measure ((E) w)) :
    letI := C.topology
    ∀ [∀ w : V, BorelSpace ((E) w)] [∀ w : V, IsHaarMeasure (m w)],
      kpTraceArchConvolution C.datum m C.ε.val u := by
  let := C.topology
  have := C.group
  intro _ _ v
  let hv := IsTotallyComplex.isComplex v
  obtain ⟨_,_,_⟩ := cover_topology hv C
  obtain ⟨a,ha⟩ := coverPower_scaled hv C μ (m (.inr v))
  refine ⟨_,_,coverPower_input hv C μ (R v) 0,coverPower_input hv C μ (R v) j,
    a,Complex.ofReal_ne_zero.mpr (ha (R v)).1.ne', fun y => ?_⟩
  rw [h.2 v]
  simpa only [zero_add] using (ha (R v)).convolution 0 j y
end HasArchPowerFactors
end Factors

namespace HasArchPowerFactors
variable {C : KPTraceCoverData hζ (r+1) c}
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  {μ : Measure (GeneralLinear (r+1) ℂ)} [IsHaarMeasure μ] {R : NumberField.InfinitePlace K → ℝ} {j : ℕ}
  {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
  {u : ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ}

theorem localTest (h : HasArchPowerFactors C μ R j f u) (v : I) :
    C.LocalTest (.inr v) (f (.inr v)) (u (.inr v)) := by
  let := C.topology
  rw [h.1 v]
  obtain ⟨hc,hs,_⟩ := linearPower_input (IsTotallyComplex.isComplex v) μ n (R v) j
  exact ⟨hc,hs,(h.input v).2⟩

theorem linearSmooth (h : HasArchPowerFactors C μ R j f u) : kpTraceLinearArchSmooth f := by
  intro v
  rw [h.1 v]
  exact (linearPower_input (IsTotallyComplex.isComplex v) μ n (R v) j).2.2
end HasArchPowerFactors
end Langlands.KazhdanPatterson.KPArchRadial
