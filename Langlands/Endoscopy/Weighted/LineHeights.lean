import Langlands.Endoscopy.Weighted.SegmentFaces

/-! # Detecting a transverse segment from confinement to a line -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory GMFamily Classical Module Submodule ChamberWeight
open scoped RealInnerProductSpace
universe u v w
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- A positive orthogonal set on a line takes only the two extreme
values. The endpoints can coincide. -/
theorem endpoints_of_line (hr : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hy : IsPositiveOrthogonalSet R a Y)
    {x : E} (hxa : x ∈ a) (hx : x ≠ 0)
    (hl : ∀ P Q : parabolics R a, (Y P.val : E) - Y Q.val ∈ ℝ ∙ x) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ y,
      Set.range (fun P : parabolics R a => (Y P.val : E)) =
        Set.range (ends (fun _ : Unit => y) x t) := by
  obtain ⟨S, hS, hs⟩ := exists_parabolic_posSet_subset hr hxa
  obtain ⟨T, hT, ht⟩ := exists_parabolic_posSet_subset hr (a.neg_mem hxa)
  have step (P Q : parabolics R a) (h : ⟪x, (Y Q.val : E)⟫ ≤ ⟪x, (Y P.val : E)⟫) :
      ∃ t : ℝ, 0 ≤ t ∧ (Y P.val : E) - Y Q.val = t • x := by
    obtain ⟨t, he⟩ := mem_span_singleton.mp (hl P Q)
    refine ⟨t, ?_, he.symm⟩
    apply nonneg_of_mul_nonneg_left _ (real_inner_self_pos.mpr hx)
    rw [← real_inner_smul_right, he, inner_sub_right]
    exact sub_nonneg.mpr h
  have hmax {P} (hp : P ∈ parabolics R a) :=
    WeightProjection.inner_le_of_posSet_subset hr ha hy hxa hS hs hp
  have hmin (P) (hp : P ∈ parabolics R a) : ⟪x, (Y T : E)⟫ ≤ ⟪x, (Y P : E)⟫ := by
    simpa only [inner_neg_left, neg_le_neg_iff] using
      WeightProjection.inner_le_of_posSet_subset hr ha hy (a.neg_mem hxa) hT ht hp
  obtain ⟨t, ht₀, he⟩ := step ⟨S, hS⟩ ⟨T, hT⟩ (hmax hT)
  have hst : (Y S : E) = (Y T : E) + t • x := (sub_eq_iff_eq_add'.mp he)
  refine ⟨t, ht₀, Y T, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨P, hP⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.mp hP
    have hm (Q) (hQ : Q ∈ parabolics R a)
        (hle : ⟪p, (Y (posSet R p) : E)⟫ ≤ ⟪p, (Y Q : E)⟫) : Y Q = Y (posSet R p) := by
      have g := WeightProjection.gallery hr ha hy hp.1 hp
        (fun _ hb => (mem_posSet.mp hb).2.le) _ Q hQ rfl
      exact g.2 (fun _ hb _ => (mem_posSet.mp hb).2) (g.1.antisymm hle)
    rcases le_total 0 ⟪p, x⟫ with h | h
    · refine ⟨((), true), hst.symm.trans (congrArg Subtype.val (hm S hS ?_))⟩
      obtain ⟨c, hc, heq⟩ := step ⟨S, hS⟩ ⟨_, hP⟩ (hmax hP)
      change (Y S : E) - Y (posSet R p) = c • x at heq
      rw [← sub_nonneg, ← inner_sub_right, heq, real_inner_smul_right]
      exact mul_nonneg hc h
    · refine ⟨((), false), congrArg Subtype.val (hm T hT ?_)⟩
      obtain ⟨c, hc, heq⟩ := step ⟨_, hP⟩ ⟨T, hT⟩ (hmin _ hP)
      change (Y (posSet R p) : E) - Y T = c • x at heq
      rw [← sub_nonpos, ← inner_sub_right, heq, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hc h
  · rintro _ ⟨⟨_, b⟩, rfl⟩
    cases b
    · exact ⟨⟨T, hT⟩, rfl⟩
    · exact ⟨⟨S, hS⟩, hst⟩

namespace HeightBlock
variable (B : HeightBlock.{u,v,w} a)

/-- Differences of chamber heights on support lie in the specified subspace. -/
def DifferencesIn (R : Finset E) (W : Submodule ℝ E) : Prop :=
  ∀ c, ∀ᵐ u ∂B.ν c, B.f c u ≠ 0 → ∀ P Q : parabolics R a,
    (↑(-B.H c u P.val) : E) - ↑(-B.H c u Q.val) ∈ W

theorem segmentHeights_of_line (hr : IsRootSet R) (ha : IsLeviSpace R a)
    (hb : B.Admissible R) {x : E} (hxa : x ∈ a) (hx : x ≠ 0)
    (hl : B.DifferencesIn R (ℝ ∙ x)) : ∃ t, B.SegmentHeights R x t := by
  let H (c : B.C) (u : B.X c) (t : ℝ) := 0 ≤ t ∧ ∃ y,
    Set.range (fun P : parabolics R a => (↑(-B.H c u P.val) : E)) =
      Set.range (ends (fun _ : Unit => y) x t)
  refine ⟨fun c u => Classical.epsilon (H c u), fun c => ?_⟩
  filter_upwards [hl c] with u hu
  intro hf
  exact Classical.epsilon_spec (show ∃ t, H c u t from
    endpoints_of_line hr ha (hb.positive c u hf) hxa hx (hu hf))

end HeightBlock

namespace LeviBlock
variable {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {G : LeviSpaces ι E} {T : LeviRootRow G ⊤} (B : LeviBlock.{u,v,w} T)

theorem segment_of_line {x : E} (hx : x ≠ 0) {N : ι} (hn : x ∈ G.relative N)
    (hd : finrank ℝ (G.relative N) = 1) (hl : B.block.DifferencesIn T.R (G.relative N)) :
    B.Segment x B.block.mass (B.value N) := by
  have hne : N ≠ ⊥ := by
    rintro rfl
    rw [LeviSpaces.relative, inf_orthogonal_eq_bot, finrank_bot] at hd
    exact zero_ne_one hd
  have hm : ℝ ∙ x ≤ G.relative N := span_le.mpr (Set.singleton_subset_iff.mpr hn)
  have he := Submodule.eq_of_le_of_finrank_le hm (by rw [hd, finrank_span_singleton hx])
  obtain ⟨t, ht⟩ := B.block.segmentHeights_of_line T.root T.levi B.admissible hn.1 hx (he.symm ▸ hl)
  have hs : B.Segment x B.block.mass (B.block.moment t * ‖x‖) := ⟨rfl, t, ht, rfl⟩
  rw [B.value_of_segment hs, LeviSpaces.transverseValue, ite_eq_right hne, ite_eq_left ⟨hd, hn⟩]
  exact hs

end LeviBlock
end Langlands.Endoscopy.Weighted
