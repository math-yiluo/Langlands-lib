import Langlands.Automorphic.OperatorJointVectorRecovery
import Langlands.Automorphic.CuspidalJointAdmissibility
import Langlands.Automorphic.JointCompactProjection
import Langlands.Global.FiniteAdelicGL.BasicNeighbourhood

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option Elab.async false

namespace Langlands.KazhdanPatterson

open Langlands.Automorphic Langlands.Global FiniteAdelicGL

section Joint
variable {G C A Y : Type} [Group G] [TopologicalSpace G] [Group C] [AddCommGroup A] [Module ℂ A]
  {ρ : Representation ℂ G A} {κ : Representation ℂ C A} {D : Y → Module.End ℂ A}
  (b : OperatorUnitaryFormCore ρ κ D) (L : OpenSubgroup G)

/-- The images in the completion of evaluations of trivial-type multiplicity maps at level `L`. -/
def kpJointLevelSpan : Submodule ℂ b.HilbertCompletion :=
  (KFiniteDual.evalSum (jointMultiplicitySpace ρ κ L.toSubgroup
    (Representation.trivial ℂ C (Fin 1 → ℂ)))).range.map b.toHilbert

theorem kpJointLevelSpan_finite (hadm : IsJointlyAdmissible ρ κ) :
    FiniteDimensional ℂ (kpJointLevelSpan b L) := by
  let σ := Representation.trivial ℂ C (Fin 1 → ℂ)
  let M := jointMultiplicitySpace ρ κ L.toSubgroup σ
  let : FiniteDimensional ℂ M := hadm L 1 σ
  let : FiniteDimensional ℂ (KFiniteDual.evalSum M).range := LinearMap.finiteDimensional_range _
  exact Module.Finite.map _ _

theorem mem_kpJointLevelSpan (hb : b.JointVectorRecovery) (x : b.HilbertCompletion)
    (hf : ∀ d ∈ L, b.completedFiniteRepresentation d x = x)
    (hi : ∀ k, b.completedCompactRepresentation k x = x) :
    x ∈ kpJointLevelSpan b L := by
  have hfin : FiniteVectors.IsFiniteVector b.completedCompactRepresentation x := by
    unfold FiniteVectors.IsFiniteVector FiniteVectors.orbitSpan
    have he : (fun k => b.completedCompactRepresentation k x) = fun _ : C => x := funext hi
    rw [he, Set.range_const]
    exact Module.Finite.span_of_finite ℂ (Set.finite_singleton _)
  obtain ⟨v, rfl⟩ := (hb x).mp ⟨⟨L, fun d => hf d.val d.property⟩, hfin⟩
  have hv (d : L.toSubgroup) : ρ d.val v = v := b.toHilbert_injective
    ((b.completedFiniteRepresentation_toHilbert d.val v).symm.trans (hf d.val d.property))
  have hk (k : C) : κ k v = v := b.toHilbert_injective
    ((b.completedCompactRepresentation_toHilbert k v).symm.trans (hi k))
  let M := jointMultiplicitySpace ρ κ L.toSubgroup (Representation.trivial ℂ C (Fin 1 → ℂ))
  let φ : (Fin 1 → ℂ) →ₗ[ℂ] A := (LinearMap.proj 0).smulRight v
  have hm : φ ∈ M := by
    refine ⟨fun z d => ?_, fun k z => ?_⟩
    · change ρ d.val (z 0 • v) = z 0 • v
      rw [map_smul, hv]
    · change z 0 • v = κ k (z 0 • v)
      rw [map_smul, hk]
  refine ⟨v, ?_, rfl⟩
  have he : φ (fun _ => 1) = v := one_smul ℂ v
  exact he ▸ KFiniteDual.apply_mem_range_evalSum M hm (fun _ => 1)

end Joint

section Level
variable {K : Type} [Field K] [NumberField K] (n : ℕ) (V : Finset (FinitePlace K))
  (U : ∀ v : V, OpenSubgroup (FiniteLocalGL K n v.val))

open scoped Classical
/-- A common open level for integral invariance off `V` and the selected local levels on `V`. -/
def kpLinearJointLevel : OpenSubgroup (FiniteAdelicGL K n) :=
  standardIntegral K n ⊓ Finset.univ.inf fun v : V => (U v).comap
    (localProjection K n v.val).toMonoidHom (localProjection K n v.val).continuous

private theorem closed_local_mem (T : Set (FiniteAdelicGL K n)) (ht : IsClosed T) (ho : 1 ∈ T)
    (hm : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) (d : FiniteAdelicGL K n)
    (hd : ∀ v, localInclusion K n v (localProjection K n v d) ∈ T) : d ∈ T := by
  classical
  by_contra hn
  obtain ⟨S, W, hW, _, hw⟩ := exists_basic_nhds K n Tᶜ ht.isOpen_compl d hn
  have approx (s : Finset (FinitePlace K)) : ∃ a ∈ T,
      (∀ v ∈ s, localProjection K n v a = localProjection K n v d) ∧
      ∀ v ∉ s, localProjection K n v a = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, ho, by simp, fun v _ => map_one _⟩
    | @insert w s hws ih =>
      obtain ⟨a, ha, hi, he⟩ := ih
      refine ⟨_, hm _ (hd w) a ha, ?_, ?_⟩
      · intro v hv
        rw [map_mul]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [localProjection_localInclusion, he _ hws, mul_one]
        · rw [localProjection_localInclusion_of_ne K n w v (fun h => hws (h ▸ hv)), one_mul, hi _ hv]
      · intro v hv
        simp only [Finset.mem_insert, not_or] at hv
        rw [map_mul, localProjection_localInclusion_of_ne K n w v hv.1, one_mul, he _ hv.2]
  obtain ⟨a, ha, hi, he⟩ := approx S
  exact hw a (fun v hv => (hi v hv).symm ▸ (hW v hv).2)
    (fun v hv => (he v hv).symm ▸ (localIntegral K n v).one_mem) ha

/-- The selected local invariances of one vector imply invariance by a common open level. -/
theorem kpLinearJointLevel_fixed {H : Type} [AddCommGroup H] [Module ℂ H]
    [TopologicalSpace H] [T2Space H] (π : Representation ℂ (FiniteAdelicGL K n) H)
    (x : H) (hc : Continuous fun d => π d x)
    (hi : ∀ v : V, ∀ g ∈ U v, π (localInclusion K n v.val g) x = x)
    (ho : ∀ v ∉ V, ∀ g ∈ localIntegral K n v, π (localInclusion K n v g) x = x)
    (d : FiniteAdelicGL K n) (hd : d ∈ kpLinearJointLevel n V U) : π d x = x := by
  refine closed_local_mem n {a | π a x = x} (isClosed_eq hc continuous_const)
    (show π 1 x = x by rw [map_one]; rfl) ?_ d ?_
  · intro a ha b hb
    change π a x = x at ha
    change π b x = x at hb
    change π (a * b) x = x
    rw [map_mul, Module.End.mul_apply, hb, ha]
  · intro v
    by_cases hv : v ∈ V
    · let w : V := ⟨v, hv⟩
      have hle : kpLinearJointLevel n V U ≤ (U w).comap
          (localProjection K n w.val).toMonoidHom (localProjection K n w.val).continuous :=
        inf_le_of_right_le (Finset.inf_le (Finset.mem_univ w))
      exact hi w _ (hle hd)
    · have hle : kpLinearJointLevel n V U ≤ standardIntegral K n := inf_le_left
      exact ho v hv _ ((mem_standardIntegral_iff_local K n d).mp (hle hd) v)

end Level
end Langlands.KazhdanPatterson
