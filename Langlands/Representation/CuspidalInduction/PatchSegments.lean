import Langlands.Representation.CuspidalInduction.ChartRank
/-! The segment calculus and initial carrier from an actual pair of
points in a convex patch. There is no dependence on an ambient chart
containing three arbitrary building points. -/
noncomputable section
namespace CuspidalInduction
open Langlands.Topology.Polyhedral Filter Topology AffineMap
universe u v w
variable {X : Type u} [PartialOrder X] {T : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {cell : T → X} {line : T → T → ℝ → T}

namespace Patch
variable {K : Langlands.Topology.Polyhedral.Complex E}
theorem first_hit {x z : E} (cover : segment ℝ x z ⊆ K.support) :
    ∃ T : K.Face, x ∈ T.val ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, lineMap x z r ∈ T.region := by
  have all : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ T : K.Face, lineMap x z r ∈ T.region :=
    small_pos.mono fun r hr => Complex.mem_support.mp
      (cover (lineMap_mem_segment ℝ x z ⟨hr.1.le,hr.2.le⟩))
  obtain ⟨T,h⟩ := frequently_exists.mp all.frequently
  have ht : Tendsto (lineMap x z) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa only [lineMap_apply_zero] using
      ((lineMap_continuous (p := x) (q := z)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hx : x ∈ T.val := T.compact.isClosed.mem_of_frequently_of_tendsto
    (h.mono fun _ ha => T.region_subset ha) ht
  refine ⟨T,hx,?_⟩
  obtain ⟨r,hr,hr',-⟩ := (h.and_eventually small_pos).exists
  have low : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr')
  filter_upwards [low,small_pos] with s hs hs'
  have hmem : s / r ∈ Set.Ioo 0 1 := ⟨div_pos hs'.1 hr',(div_lt_one hr').mpr hs⟩
  have hl := lineMap_mem_openSegment ℝ x (lineMap x z r) hmem
  rw [lineMap_lineMap_right,div_mul_cancel₀ _ hr'.ne',openSegment_symm] at hl
  exact T.openSegment_subset_region hr hx hl

end Patch

namespace Patches
variable (A : Patches cell line E) (whole : A.Whole)

include whole in
theorem coordinates (x z : T) :
    ∃ M ∈ A.pieces, ∃ u ∈ M.K.support, ∃ v ∈ M.K.support, M.f u = x ∧ M.f v = z := by
  obtain ⟨M,hM,⟨B,hB⟩,⟨C,hC⟩⟩ := A.together (cell x) (cell z)
  obtain ⟨u,hu,eu⟩ := whole M hM B x hB.symm
  obtain ⟨v,hv,ev⟩ := whole M hM C z hC.symm
  exact ⟨M,hM,u,B.subset_support (B.region_subset hu),v,
    C.subset_support (C.region_subset hv),eu,ev⟩

include whole in
theorem first_label (x z : T) :
    ∃ c : X, ∀ᶠ r : ℝ in 𝓝[>] 0, cell (line x z r) = c := by
  obtain ⟨M,_,u,hu,v,hv,rfl,rfl⟩ := A.coordinates whole x z
  obtain ⟨B,_,hit⟩ := Patch.first_hit (M.convex.segment_subset hu hv)
  refine ⟨M.label B,?_⟩
  filter_upwards [hit,Patch.small_pos] with r hr h
  rw [← M.straight _ hu _ hv r ⟨h.1.le,h.2.le⟩]
  exact M.cells B _ hr

include whole in
theorem portion (x z : T) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    line (line x z a) (line x z b) s = line x z (a+s*(b-a)) := by
  obtain ⟨M,_,u,hu,v,hv,rfl,rfl⟩ := A.coordinates whole x z
  have mem (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      lineMap u v t ∈ M.K.support := M.convex.segment_subset hu hv (lineMap_mem_segment _ _ _ ht)
  have eq : lineMap a b s = a+s*(b-a) := by rw [lineMap_apply_module]; simp only [smul_eq_mul];ring
  have hi : lineMap a b s ∈ Set.Icc (0:ℝ) 1 :=
    (convex_Icc _ _).segment_subset ha hb (lineMap_mem_segment ℝ _ _ hs)
  rw [← M.straight _ hu _ hv a ha,← M.straight _ hu _ hv b hb,
    ← M.straight _ (mem a ha) _ (mem b hb) s hs,← apply_lineMap,← eq,
    M.straight _ hu _ hv _ hi]

variable [TopologicalSpace T] (cont : ∀ M ∈ A.pieces, ContinuousOn M.f M.K.support)

include whole cont in
theorem segments : Segments line (alongSegment line) := by
  constructor
  · intro x z
    obtain ⟨M,_,u,hu,v,hv,rfl,rfl⟩ := A.coordinates whole x z
    rw [← M.straight _ hu _ hv 0 (Set.left_mem_Icc.mpr zero_le_one),lineMap_apply_zero]
  · intro x z
    obtain ⟨M,_,u,hu,v,hv,rfl,rfl⟩ := A.coordinates whole x z
    rw [← M.straight _ hu _ hv 1 (Set.right_mem_Icc.mpr zero_le_one),lineMap_apply_one]
  · intro x z
    obtain ⟨M,hM,u,hu,v,hv,rfl,rfl⟩ := A.coordinates whole x z
    have sub : Set.MapsTo (lineMap u v) (Set.Icc (0:ℝ) 1) M.K.support :=
      fun r hr => M.convex.segment_subset hu hv (lineMap_mem_segment _ _ _ hr)
    exact ((cont M hM).comp lineMap_continuous.continuousOn sub).congr
      fun r hr => (M.straight _ hu _ hv r hr).symm
  · exact fun _ _ => rfl
  exact A.portion whole

end Patches
end CuspidalInduction
