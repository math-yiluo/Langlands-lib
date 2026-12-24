import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # Closed coefficient presentations from small representatives -/

noncomputable section
open Filter Set Topology TopologicalSpace
open scoped Pointwise
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.JetLifts

variable {F I : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]

/-- Every zero neighborhood contains the common kernel of finitely many coordinates. -/
def FiniteOrder (T : F →L[ℂ] (I → ℂ)) : Prop :=
  ∀ U ∈ 𝓝 (0 : F), ∃ s : Finset I, ∀ x, (∀ i ∈ s, T x i = 0) → x ∈ U

theorem FiniteOrder.inducing {T : F →L[ℂ] (I → ℂ)} (h : FiniteOrder T) :
    IsInducing T := by
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (tendsto_iff_comap.mp (by
    simpa only [map_zero] using T.continuous.tendsto 0)) ?_
  intro U hU
  obtain ⟨V, hVo, hV, hadd⟩ := exists_open_nhds_zero_add_subset hU
  obtain ⟨s, hs⟩ := h V (hVo.mem_nhds hV)
  let π : (I → ℂ) → (s → ℂ) := fun f i => f i
  have hπ : Continuous π := continuous_pi fun i => continuous_apply i.val
  let L : F →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun i => (LinearMap.proj i.val).comp T.toLinearMap
  have ho := L.rangeRestrict.isOpenMap_of_finiteDimensional L.surjective_rangeRestrict
  obtain ⟨W, hWo, he⟩ := isOpen_induced_iff.mp (ho V hVo)
  have hW : π 0 ∈ W := by
    change (0 : LinearMap.range L) ∈ Subtype.val ⁻¹' W
    rw [he]
    exact ⟨0, hV, map_zero _⟩
  refine mem_comap.mpr ⟨π ⁻¹' W, (hWo.preimage hπ).mem_nhds hW, ?_⟩
  intro x hx
  change L.rangeRestrict x ∈ Subtype.val ⁻¹' W at hx
  rw [he] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hsub : x - y ∈ V := by
    apply hs
    intro i hi
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact congrFun (congrArg Subtype.val hxy.symm) ⟨i, hi⟩
  exact hadd ⟨x - y, hsub, y, hy, sub_add_cancel _ _⟩

theorem finiteOrder_iff_inducing (T : F →L[ℂ] (I → ℂ)) :
    FiniteOrder T ↔ IsInducing T := by
  refine ⟨FiniteOrder.inducing, fun h U hU => ?_⟩
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero] at h
  rw [h, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi, exists_finite_iff_finset] at hV
  obtain ⟨s, W, hW, hw⟩ := hV
  refine ⟨s, fun x hx => hVU (hw ?_)⟩
  intro i hi
  rw [hx i hi]
  exact mem_of_mem_nhds (hW i)

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E]

/-- For each neighborhood in the space of representatives, finitely many vanishing
coefficients suffice to choose a representative in the neighborhood. -/
def SmallLifts (P : E →L[ℂ] F) (T : F →L[ℂ] (I → ℂ)) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ s : Finset I, ∀ x, (∀ i ∈ s, T (P x) i = 0) →
    ∃ y ∈ U, P y = P x

variable {P : E →L[ℂ] F} {T : F →L[ℂ] (I → ℂ)}

omit [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [IsUniformAddGroup E] [ContinuousSMul ℂ E] in
theorem SmallLifts.finiteOrder (h : SmallLifts P T) (onto : Function.Surjective P) :
    FiniteOrder T := by
  intro U hU
  have hu : P ⁻¹' U ∈ 𝓝 (0 : E) :=
    P.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨s, hs⟩ := h _ hu
  refine ⟨s, fun z hz => ?_⟩
  obtain ⟨x, rfl⟩ := onto z
  obtain ⟨y, hy, he⟩ := hs x hz
  rw [← he]
  exact hy

omit [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] in
theorem SmallLifts.closed [FirstCountableTopology E] [CompleteSpace E]
    (h : SmallLifts P T) (onto : Function.Surjective P) : IsClosed (Set.range T) := by
  let K := P.ker
  let B := K.liftQL P le_rfl
  have hq : SmallLifts K.mkQL (T.comp B) := by
    intro U hU
    obtain ⟨s, hs⟩ := h U hU
    refine ⟨s, fun x hx => ?_⟩
    obtain ⟨y, hy, he⟩ := hs x hx
    refine ⟨y, hy, (Submodule.Quotient.eq K).mpr ?_⟩
    change P (y - x) = 0
    rw [map_sub, he, sub_self]
  have hi := (hq.finiteOrder K.isQuotientMap_mkQL.surjective).inducing
  have hr : Set.range T = Set.range (T.comp B) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := onto x
      exact ⟨K.mkQL y, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨B x, rfl⟩
  rw [hr]
  let : UniformSpace (E ⧸ K) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (E ⧸ K) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (E ⧸ K) := QuotientAddGroup.completeSpace_right E K.toAddSubgroup
  exact (AddMonoidHom.isUniformInducing_of_isInducing hi).isComplete_range.isClosed

theorem SmallLifts.closedEmbedding [FirstCountableTopology E] [CompleteSpace E] [T0Space F]
    (h : SmallLifts P T) (onto : Function.Surjective P) : IsClosedEmbedding T :=
  ⟨(h.finiteOrder onto).inducing.isEmbedding, h.closed onto⟩

end Langlands.Endoscopy.GeometricTransfer.JetLifts
