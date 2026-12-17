import Langlands.Covering.KazhdanPatterson.KPSectionFamilyTransport
import Langlands.Covering.KazhdanPatterson.KPSectionTensorExtension
import Langlands.Covering.KazhdanPatterson.KPTraceLinearRegularity
import Langlands.Covering.KazhdanPatterson.KPArchAdelicTensors

/-! # Finite changes in tensors with prescribed archimedean powers -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Filter Function _root_.Topology
open HarmonicAnalysis HarmonicAnalysis.Distribution kpTraceCentreCoordinates
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (μ : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure μ]
  (R : NumberField.InfinitePlace K → ℝ) (j : ℕ)
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => Global.FinitePlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "E" => fun w => (C.datum.localCocycle w).Extension
local notation "D" => C.datum
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
variable (f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ)
  (u : ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ)

/-- A tensor pair with prescribed archimedean powers and locally constant finite factors. -/
def IsPowerSectionPair : Prop :=
  letI := C.topology
  HasArchPowerFactors C μ R j f u ∧ kpTraceTensorFactors D C.ε.val f u ∧
    (∀ v : W, IsLocallyConstant (f (.inl v))) ∧ (∀ v : W, IsLocallyConstant (u (.inl v)))

namespace IsPowerSectionPair
variable {C μ R j f u} (h : IsPowerSectionPair C μ R j f u)
include h

theorem changeAt [Fintype (rootsOfUnity n K)] (v : W) (a : SchwartzBruhat ((L) (.inl v))) :
    letI := C.topology
    letI := C.group
    ∀ b : SchwartzBruhat ((E) (.inl v)), IsPowerSectionPair C μ R j
      (update f (.inl v) (a : (L) (.inl v) → ℂ)) (sectionCoverUpdate (.inl v) D C.ε.val u b) := by
  let := C.topology
  have := C.group
  intro b
  let t := antiGenuineProjection (NormalizedTwoCocycle.Extension.inl (C.datum.localCocycle (.inl v))) C.ε.val b
  obtain ⟨ha,ht,hl,hu⟩ := h
  refine ⟨⟨fun w => ?_,fun w => ?_⟩,⟨fun i => ?_,fun i => ?_,?_,
    sectionCoverUpdate_genuine (.inl v) D C.ε.val ht.2.2.2.1 b,fun i => ?_,fun i => ?_,?_⟩,
    fun w => ?_,fun w => ?_⟩
  · rw [update_of_ne (by simp),ha.1]
  · rw [sectionCoverUpdate,update_of_ne (by simp),ha.2]
  · by_cases hi : i = .inl v
    · subst i; rw [update_self]; exact a.continuous
    rw [update_of_ne hi]; exact ht.1 i
  · by_cases hi : i = .inl v
    · subst i; rw [update_self]; exact a.hasCompactSupport
    rw [update_of_ne hi]; exact ht.2.1 i
  · filter_upwards [ht.2.2.1,eventually_cofinite_ne (Sum.inl v : V)] with i hi hn
    rwa [update_of_ne hn]
  · by_cases hi : i = .inl v
    · subst i; rw [sectionCoverUpdate,update_self]; exact t.continuous
    rw [sectionCoverUpdate,update_of_ne hi]; exact ht.2.2.2.2.1 i
  · by_cases hi : i = .inl v
    · subst i; rw [sectionCoverUpdate,update_self]; exact t.hasCompactSupport
    rw [sectionCoverUpdate,update_of_ne hi]; exact ht.2.2.2.2.2.1 i
  · filter_upwards [ht.2.2.2.2.2.2,eventually_cofinite_ne (Sum.inl v : V)] with i hi hn
    rwa [sectionCoverUpdate,update_of_ne hn]
  · by_cases hw : w = v
    · subst w; rw [update_self]; exact a.locallyConstant
    rw [update_of_ne (by simpa using hw)]; exact hl w
  · by_cases hw : w = v
    · subst w; rw [sectionCoverUpdate,update_self]; exact t.locallyConstant
    rw [sectionCoverUpdate,update_of_ne (by simpa using hw)]; exact hu w

theorem levels (v : W) :
    letI := C.topology
    letI := C.datum.adelicTopology
    let l := finiteLinearTensor (fun i : W => f (.inl i))
    let t := finiteCoverTensor D C.ε.val⁻¹ (fun i : W => u (.inl i))
    HasCommonRightLevel (fun _ : Unit => l) ∧ HasCompactSupport l ∧
    HasCommonRightLevel (fun _ : Unit => t) ∧ HasCompactSupport t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  obtain ⟨_,ht,hl,hu⟩ := h
  obtain ⟨l,hl',t,ht'⟩ := finiteTensor_levels D C.levels C.proj (f := fun _ : Unit => f)
    (u := fun _ => u) (fun _ => ht) () v (fun _ _ _ => rfl) (fun _ _ _ => rfl) hl hu (by
      obtain ⟨U,ho,h1,hU⟩ := kpTrace_local_right_level (hl v) (ht.2.1 _)
      exact (ho.eventually_mem h1).mono fun k hk _ g => hU g k hk) (by
      obtain ⟨U,ho,h1,hU⟩ := kpTrace_local_right_level (hu v) (ht.2.2.2.2.2.1 _)
      exact (ho.eventually_mem h1).mono fun k hk _ g => hU g k hk)
  exact ⟨l,hl' (),t,ht' ()⟩

end IsPowerSectionPair
end Langlands.KazhdanPatterson.KPArchRadial
