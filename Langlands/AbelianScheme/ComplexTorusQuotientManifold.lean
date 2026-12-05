import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Covering.Quotient
import Mathlib.Algebra.Module.ZLattice.Basic

/-! # The complex torus `ℂ^d / Λ` as a compact analytic manifold -/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AbelianScheme.ComplexTorusQuotient

variable {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ))

/-- The quotient group `ℂ^d / Λ`. -/
def Torus : Type := (Fin d → ℂ) ⧸ Λ.toAddSubgroup

instance : AddCommGroup (Torus Λ) := inferInstanceAs (AddCommGroup ((Fin d → ℂ) ⧸ Λ.toAddSubgroup))

instance : TopologicalSpace (Torus Λ) :=
  inferInstanceAs (TopologicalSpace ((Fin d → ℂ) ⧸ Λ.toAddSubgroup))

/-- The quotient map `ℂ^d → ℂ^d / Λ`. -/
def proj : (Fin d → ℂ) → Torus Λ := QuotientAddGroup.mk

theorem proj_surjective : Function.Surjective (proj Λ) := QuotientAddGroup.mk_surjective

theorem continuous_proj : Continuous (proj Λ) := continuous_quot_mk

theorem proj_eq_iff (x y : Fin d → ℂ) : proj Λ x = proj Λ y ↔ x - y ∈ Λ := by
  change (QuotientAddGroup.mk x : (Fin d → ℂ) ⧸ Λ.toAddSubgroup) = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq]
  change -x + y ∈ Λ ↔ x - y ∈ Λ
  rw [show x - y = -(-x + y) by abel, Λ.neg_mem_iff]

/-- A function on `ℂ^d` that is constant on the cosets of `Λ` descends to the torus. -/
def lift {α : Sort*} (f : (Fin d → ℂ) → α) (hf : ∀ x y, x - y ∈ Λ → f x = f y) :
    Torus Λ → α :=
  Quotient.lift (s := QuotientAddGroup.leftRel Λ.toAddSubgroup) f fun x y hxy =>
    hf x y ((proj_eq_iff Λ x y).mp (Quotient.sound hxy))

@[simp]
theorem lift_proj {α : Sort*} (f : (Fin d → ℂ) → α) (hf : ∀ x y, x - y ∈ Λ → f x = f y)
    (x : Fin d → ℂ) : lift Λ f hf (proj Λ x) = f x := rfl

variable [DiscreteTopology Λ]

theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj Λ) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm Λ.toAddSubgroup
    DiscreteTopology.isDiscrete).isCoveringMap.isLocalHomeomorph

instance : ChartedSpace (Fin d → ℂ) (Torus Λ) :=
  (isLocalHomeomorph_proj Λ).chartedSpace (proj_surjective Λ)

/-- A continuous map moving each point of an open set by a vector of `Λ` agrees near each point
of the set with a translation. -/
theorem eventuallyEq_add_of_sub_mem {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f : (Fin d → ℂ) → Fin d → ℂ} (hf : ContinuousOn f U) (hΛ : ∀ y ∈ U, f y - y ∈ Λ)
    {y₀ : Fin d → ℂ} (hy₀ : y₀ ∈ U) :
    f =ᶠ[𝓝 y₀] fun y => y + (f y₀ - y₀) := by
  have hc : f y₀ - y₀ ∈ Λ := hΛ y₀ hy₀
  have hopen : IsOpen ({⟨f y₀ - y₀, hc⟩} : Set Λ) := isOpen_discrete _
  obtain ⟨W, hW, hWc⟩ := isOpen_induced_iff.mp hopen
  have hcW : f y₀ - y₀ ∈ W := by
    have : (⟨f y₀ - y₀, hc⟩ : Λ) ∈ (Subtype.val ⁻¹' W : Set Λ) := by rw [hWc]; rfl
    exact this
  have hg : ContinuousAt (fun y => f y - y) y₀ :=
    (hf.continuousAt (hU.mem_nhds hy₀)).sub continuousAt_id
  filter_upwards [hU.mem_nhds hy₀, hg.preimage_mem_nhds (hW.mem_nhds hcW)] with y hy hyW
  have hmem : (⟨f y - y, hΛ y hy⟩ : Λ) ∈ (Subtype.val ⁻¹' W : Set Λ) := hyW
  rw [hWc, mem_singleton_iff, Subtype.mk.injEq] at hmem
  rw [← hmem]
  abel

theorem contDiffAt_of_sub_mem {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f : (Fin d → ℂ) → Fin d → ℂ} (hf : ContinuousOn f U) (hΛ : ∀ y ∈ U, f y - y ∈ Λ)
    {y₀ : Fin d → ℂ} (hy₀ : y₀ ∈ U) : ContDiffAt ℂ ω f y₀ :=
  (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
    (eventuallyEq_add_of_sub_mem Λ hU hf hΛ hy₀)

/-- A local section `L` of the projection, composed with the projection, is analytic at every
point that the projection sends into the domain of `L`. -/
theorem contDiffAt_comp_proj (L : OpenPartialHomeomorph (Torus Λ) (Fin d → ℂ))
    (hL : ∀ q ∈ L.source, proj Λ (L q) = q) {y : Fin d → ℂ} (hy : proj Λ y ∈ L.source) :
    ContDiffAt ℂ ω (L ∘ proj Λ) y := by
  refine contDiffAt_of_sub_mem Λ (L.open_source.preimage (continuous_proj Λ))
    (L.continuousOn.comp (continuous_proj Λ).continuousOn fun _ h => h) (fun y' hy' => ?_) hy
  have h := hL _ hy'
  rw [proj_eq_iff] at h
  exact h

theorem proj_chartAt (q q' : Torus Λ) (hq' : q' ∈ (chartAt (Fin d → ℂ) q).source) :
    proj Λ (chartAt (Fin d → ℂ) q q') = q' := by
  change q' ∈ ((isLocalHomeomorph_proj Λ).localInverseAt _ ≫ₕ
    OpenPartialHomeomorph.refl _).source at hq'
  rw [OpenPartialHomeomorph.trans_source] at hq'
  change proj Λ (((isLocalHomeomorph_proj Λ).localInverseAt _ ≫ₕ
    OpenPartialHomeomorph.refl _) q') = q'
  simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.refl_apply,
    Function.comp_apply, id]
  exact (isLocalHomeomorph_proj Λ).apply_localInverseAt_of_mem hq'.1

theorem chartAt_symm_eq (q : Torus Λ) :
    ⇑(chartAt (Fin d → ℂ) q).symm = proj Λ := by
  change ⇑((isLocalHomeomorph_proj Λ).localInverseAt _ ≫ₕ
    OpenPartialHomeomorph.refl _).symm = proj Λ
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
    (isLocalHomeomorph_proj Λ).localInverseAt_symm]
  rfl

instance isManifold_torus : IsManifold 𝓘(ℂ, Fin d → ℂ) ω (Torus Λ) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨q, rfl⟩ := he
  obtain ⟨q', rfl⟩ := he'
  rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.id_comp, Function.comp_id]
  intro y hy
  refine (contDiffAt_of_sub_mem Λ ((chartAt (Fin d → ℂ) q).symm.trans
    (chartAt (Fin d → ℂ) q')).open_source ?_ ?_ hy).contDiffWithinAt
  · exact ((chartAt (Fin d → ℂ) q).symm.trans (chartAt (Fin d → ℂ) q')).continuousOn
  · intro y' hy'
    rw [OpenPartialHomeomorph.trans_source] at hy'
    have h := proj_chartAt Λ q' _ hy'.2
    change chartAt (Fin d → ℂ) q' ((chartAt (Fin d → ℂ) q).symm y') - y' ∈ Λ
    rw [chartAt_symm_eq] at h ⊢
    rw [proj_eq_iff] at h
    exact h

theorem contMDiff_proj : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (proj Λ) := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨(continuous_proj Λ).continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, PartialEquiv.coe_trans,
    PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe,
    ModelWithCorners.toPartialEquiv_coe_symm, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, chartAt_self_eq,
    OpenPartialHomeomorph.refl_apply,
    OpenPartialHomeomorph.refl_symm, Function.id_comp, Function.comp_id, id_eq]
  refine (contDiffAt_comp_proj Λ (chartAt (Fin d → ℂ) (proj Λ y))
    (fun q hq => proj_chartAt Λ _ q hq) (mem_chart_source _ _)).contDiffWithinAt

theorem contMDiffOn_localInverse (y : Fin d → ℂ) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      ((isLocalHomeomorph_proj Λ).localInverseAt y)
      ((isLocalHomeomorph_proj Λ).localInverseAt y).source := by
  set L := (isLocalHomeomorph_proj Λ).localInverseAt y
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff]
  refine ⟨L.continuousAt hq, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, PartialEquiv.coe_trans,
    PartialEquiv.coe_trans_symm, ModelWithCorners.toPartialEquiv_coe,
    ModelWithCorners.toPartialEquiv_coe_symm, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, chartAt_self_eq,
    OpenPartialHomeomorph.refl_apply,
    Function.id_comp, Function.comp_id, chartAt_symm_eq]
  refine (contDiffAt_comp_proj Λ L (fun q' hq' =>
    (isLocalHomeomorph_proj Λ).apply_localInverseAt_of_mem hq') ?_).contDiffWithinAt
  rw [proj_chartAt Λ q q (mem_chart_source _ _)]
  exact hq

theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (proj Λ) := by
  intro y
  set L := (isLocalHomeomorph_proj Λ).localInverseAt y
  refine ⟨{ toPartialEquiv := L.symm.toPartialEquiv
            open_source := L.symm.open_source
            open_target := L.symm.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · change ContMDiffOn _ _ ω (⇑L.symm) _
    rw [(isLocalHomeomorph_proj Λ).localInverseAt_symm]
    exact (contMDiff_proj Λ).contMDiffOn
  · exact contMDiffOn_localInverse Λ y
  · exact (isLocalHomeomorph_proj Λ).self_mem_localInverseAt_target
  · intro z _
    change proj Λ z = L.symm z
    rw [(isLocalHomeomorph_proj Λ).localInverseAt_symm]

instance [IsZLattice ℝ Λ] : CompactSpace (Torus Λ) := by
  refine ⟨?_⟩
  have h := IsZLattice.isCompact_range_of_periodic Λ (proj Λ) (continuous_proj Λ)
    (fun z w hw => by rw [proj_eq_iff]; simpa using hw)
  rwa [(proj_surjective Λ).range_eq] at h

end Langlands.AbelianScheme.ComplexTorusQuotient
