import Langlands.BaseChange.Unitary.PrincipalSeriesRadicalHaar

/-! # Right translation in product coordinates on a unipotent group -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary.PrincipalSeries

attribute [local instance] subgroupMeasurableSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] (K : CompactOpenLevel G)
  {A C U : Subgroup G} (hA : IsClosed (A : Set G)) (hC : IsClosed (C : Set G))
  (hU : IsClosed (U : Set G)) (hu : Aubert.General.IsUnimodularModulus U hU)
  (ha : Aubert.General.IsUnimodularModulus A hA)
  (hc : Aubert.General.IsUnimodularModulus C hC)
  (e : A × C ≃ₜ U) (he : ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹)

include he hu in
private theorem cellProduct_invariant (u : U) :
    let μ := (levelHaarOn K A hA).prod (levelHaarOn K C hC)
    μ.map (fun p => e.symm (e p * u)) = μ := by
  have := locallyCompactSpace_of_isClosed hU
  have := locallyCompactSpace_of_isClosed hA
  have := locallyCompactSpace_of_isClosed hC
  have : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology (U : Set G)
  have : SecondCountableTopology A := TopologicalSpace.Subtype.secondCountableTopology (A : Set G)
  have : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set G)
  have : Fact (Aubert.General.IsUnimodularModulus U hU) := ⟨hu⟩
  let ν := (levelHaarOn K U hU).map e.symm
  have : ν.IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    have hcomp : ((g * ·) ∘ e.symm : U → A × C) =
        e.symm ∘ (· * e (1, g.2)) ∘ (e (g.1, 1) * ·) := by
      funext x
      obtain ⟨p, rfl⟩ := e.surjective x
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rw [eq_comm, Homeomorph.symm_apply_eq]
      apply Subtype.ext
      simp only [Subgroup.coe_mul, he, Prod.fst_mul, Prod.snd_mul, OneMemClass.coe_one]
      group
    change Measure.map (g * ·) (Measure.map e.symm (levelHaarOn K U hU)) = _
    rw [Measure.map_map (measurable_const_mul g) e.symm.measurable, hcomp,
      ← Measure.map_map e.symm.measurable
        ((measurable_mul_const _).comp (measurable_const_mul _)),
      ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  have : IsFiniteMeasureOnCompacts ν := Measure.IsFiniteMeasureOnCompacts.map _ e.symm
  have : Measure.IsOpenPosMeasure ν := e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  have : ν.IsHaarMeasure := { }
  let r : A × C → A × C := fun p => e.symm (e p * u)
  have hr : Measurable r := e.symm.measurable.comp ((measurable_mul_const _).comp e.measurable)
  have hv : ν.map r = ν := by
    unfold ν
    rw [Measure.map_map hr e.symm.measurable,
      show r ∘ e.symm = e.symm ∘ (· * u) by funext x; simp [r],
      ← Measure.map_map e.symm.measurable (measurable_mul_const _), map_mul_right_eq_self]
  intro μ
  change μ.map r = μ
  rw [Measure.isMulLeftInvariant_eq_smul μ ν, Measure.map_smul _ hr.aemeasurable, hv]

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- The second coordinate of right translation in the chart `(a,c) ↦ a c⁻¹`.
The input and output are expressed without inversion. -/
def cellAction (u : U) (c : C) : C := (e.symm (e (1, c⁻¹) * u)).2⁻¹

include he hu ha hc in
theorem measurePreserving_cellAction (u : U) :
    MeasurePreserving (cellAction e u) (levelHaarOn K C hC) (levelHaarOn K C hC) := by
  have := locallyCompactSpace_of_isClosed hA
  have := locallyCompactSpace_of_isClosed hC
  have : SecondCountableTopology A := TopologicalSpace.Subtype.secondCountableTopology (A : Set G)
  have : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set G)
  let F : A × C → A × C := fun p => e.symm (e p * u)
  have hF : Measurable F := e.symm.measurable.comp ((measurable_mul_const _).comp e.measurable)
  let r : C → C := fun c => (F (1,c)).2
  have hr : Measurable r := measurable_snd.comp (hF.comp (measurable_const.prodMk measurable_id))
  let D := {a : A | (a : G) ∈ K.subgroup}
  have hD : MeasurableSet D := measurableSet_level K
  let μ := levelHaarOn K A hA
  let ν := levelHaarOn K C hC
  have hrν : ν.map r = ν := by
    ext S hS
    have H := congrArg (fun m => m (D ×ˢ S)) (cellProduct_invariant K hA hC hU hu e he u)
    change (μ.prod ν).map F (D ×ˢ S) = (μ.prod ν) (D ×ˢ S) at H
    have hd : μ D = 1 := levelHaarOn_level K hA
    rw [Measure.map_apply hF (hD.prod hS), Measure.prod_prod, hd, one_mul,
      Measure.prod_apply_symm (hF (hD.prod hS))] at H
    rw [Measure.map_apply hr hS, ← H, ← lintegral_indicator_one (hr hS)]
    apply lintegral_congr
    intro c
    let b := (F (1,c)).1
    have hfc (a : A) : F (a,c) = (a*b, r c) := by
      have heq : F (a,c) = (a,1) * F (1,c) := by
        apply e.injective
        rw [show e (F (a,c)) = e (a,c) * u from e.apply_symm_apply _]
        have h1 := congrArg Subtype.val (show e (F (1,c)) = e (1,c) * u from e.apply_symm_apply _)
        simp only [he, Subgroup.coe_mul, OneMemClass.coe_one, one_mul] at h1
        apply Subtype.ext
        simp only [he, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, one_mul, mul_assoc, h1]
      rw [heq]
      exact Prod.ext rfl (one_mul _)
    by_cases h : r c ∈ S
    · rw [Set.indicator_of_mem (show c ∈ r ⁻¹' S from h)]
      have hz : (fun a => (a,c)) ⁻¹' F ⁻¹' (D ×ˢ S) = (· * b) ⁻¹' D := by
        ext a
        simp only [Set.mem_preimage, hfc, Set.mem_prod, h, and_true]
      rw [hz, ← Measure.map_apply (measurable_mul_const b) hD,
        levelHaarOn_map_mul_right K hA ha, hd]
      rfl
    · rw [Set.indicator_of_notMem (show c ∉ r ⁻¹' S from h)]
      have hz : (fun a => (a,c)) ⁻¹' F ⁻¹' (D ×ˢ S) = ∅ := by
        ext a
        simp [hfc, h]
      rw [hz, measure_empty]
  change MeasurePreserving ((·⁻¹) ∘ r ∘ (·⁻¹)) ν ν
  refine ⟨measurable_inv.comp (hr.comp measurable_inv), ?_⟩
  have hinv : ν.map (·⁻¹) = ν := levelHaarOn_map_inv K hC hc
  rw [← Measure.map_map measurable_inv (hr.comp measurable_inv),
    ← Measure.map_map hr measurable_inv, hinv, hrν, hinv]

include he in
omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem exists_mul_cellAction (u : U) (c : C) :
    ∃ a : A, (c : G) * u = a * (cellAction e u c : G) := by
  refine ⟨(e.symm (e (1,c⁻¹) * u)).1, ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply (e (1,c⁻¹) * u))
  rw [he, Subgroup.coe_mul, he] at h
  simpa only [OneMemClass.coe_one, Subgroup.coe_inv, inv_inv, one_mul, cellAction] using h.symm

end Langlands.BaseChange.Unitary.PrincipalSeries
