import Langlands.Endoscopy.Weighted.CorootPoint
import Langlands.Endoscopy.Weighted.RealLeviCuts
import Langlands.Endoscopy.Weighted.LeviRegroupingProof

/-! # The relative line of a transverse root -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard Submodule Module
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}
  {M : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  (h : InvariantCut σ M) {i : D.I}

/-- The smallest invariant Levi above the base containing a given root. -/
def rootLevi (i : D.I) : h.Interval :=
  ⟨closure σ (insert i M), (Set.subset_insert _ _).trans (subset_closure _ _), closure_cut _ _⟩

theorem mem_rootLevi (i : D.I) : i ∈ (h.rootLevi i).roots :=
  subset_closure _ _ (Set.mem_insert _ _)

theorem rootLevi_le_iff (N : h.Interval) : h.rootLevi i ≤ N ↔ i ∈ N.roots :=
  ⟨fun hle => (Interval.le_iff h |>.mp hle) (h.mem_rootLevi i),
    fun hi => (Interval.le_iff h).mpr fun _ hx => hx _ N.cut (Set.insert_subset hi N.contains)⟩

theorem corootPoint_ne_zero (he : InvariantFrame σ e) (hi : i ∉ M) :
    h.corootPoint e i ≠ 0 := by
  intro hh
  apply hi
  exact (h.corootPoint_mem_iff he i ⊥).mp (by rw [hh]; exact zero_mem _)

private theorem rootLevi_zero (v : (h.fixedSpaces e).relative (h.rootLevi i))
    (hv : ⟪relativeRoot e σ i, v.val⟫ = 0) : v = 0 := by
  have hm : v.val.val ∈ fixedFlat e σ M := v.property.1
  have hl : v.val ∈ (h.fixedSpaces e).flat (h.rootLevi i) := by
    change v.val.val ∈ fixedFlat e σ (closure σ (insert i M))
    rw [flat_closure]
    refine ⟨?_, hm.2⟩
    rintro _ ⟨j, hj, rfl⟩
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · rwa [inner_relativeRoot] at hv
    · exact hm.1 _ ⟨j, hj, rfl⟩
  apply Subtype.ext
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (v.property.2 _ hl)

theorem relative_rootLevi (he : InvariantFrame σ e) (hi : i ∉ M) :
    (h.fixedSpaces e).relative (h.rootLevi i) = ℝ ∙ h.corootPoint e i := by
  let W := (h.fixedSpaces e).relative (h.rootLevi i)
  let x : W := ⟨h.corootPoint e i, (h.corootPoint_mem_iff he i _).mpr (h.mem_rootLevi i)⟩
  have hx : ⟪relativeRoot e σ i, x.val⟫ ≠ 0 := fun hz =>
    h.corootPoint_ne_zero he hi (congrArg Subtype.val (h.rootLevi_zero x hz))
  refine le_antisymm ?_ (span_le.mpr (Set.singleton_subset_iff.mpr x.property))
  intro y hy
  let c := ⟪relativeRoot e σ i, y⟫ / ⟪relativeRoot e σ i, x.val⟫
  have hzero : (⟨y, hy⟩ : W) - c • x = 0 := by
    apply h.rootLevi_zero
    change ⟪relativeRoot e σ i, y - c • x.val⟫ = 0
    unfold c
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hx, sub_self]
  exact mem_span_singleton.mpr ⟨c, congrArg Subtype.val (sub_eq_zero.mp hzero).symm⟩

theorem finrank_rootLevi (he : InvariantFrame σ e) (hi : i ∉ M) :
    finrank ℝ ((h.fixedSpaces e).relative (h.rootLevi i)) = 1 := by
  rw [h.relative_rootLevi he hi, finrank_span_singleton (h.corootPoint_ne_zero he hi)]

/-- Every relative line containing this root comes from this same cut. -/
theorem rootLevi_eq_of_line (he : InvariantFrame σ e) (hi : i ∉ M) {N : h.Interval}
    (hn : i ∈ N.roots) (hd : finrank ℝ ((h.fixedSpaces e).relative N) = 1) :
    h.rootLevi i = N := by
  apply (h.fixedSpaces e).relative_injective
  exact Submodule.eq_of_le_of_finrank_le ((h.fixedSpaces e).relative_mono
    ((h.rootLevi_le_iff N).mpr hn)) (by rw [hd, h.finrank_rootLevi he hi])

end Langlands.Endoscopy.Weighted.InvariantCut
