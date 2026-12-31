import Langlands.Representation.CuspidalInduction.Traversal
/-! A carrier selected sufficiently near the source is unchanged on
shortening the segment. Its representative point is allowed to change. -/
noncomputable section
namespace CuspidalInduction
open Filter Topology
universe v
variable {T : Type v} [TopologicalSpace T]

theorem Patch.small_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 :=
  (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))

def alongSegment (line : T → T → ℝ → T) (x z : T) : Set T := line x z '' Set.Icc 0 1

structure Segments (line : T → T → ℝ → T) (seg : T → T → Set T) : Prop where
  start : ∀ x z, line x z 0 = x
  finish : ∀ x z, line x z 1 = z
  cont : ∀ x z, ContinuousOn (line x z) (Set.Icc 0 1)
  range : ∀ x z, seg x z = line x z '' Set.Icc 0 1
  portion : ∀ x z, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
    ∀ t ∈ Set.Icc (0:ℝ) 1, line (line x z a) (line x z b) t = line x z (a + t*(b-a))

namespace Segments
variable {line : T → T → ℝ → T} {seg : T → T → Set T}
    (D : Segments line seg) {A : Strata T} {first : T → T → T}
    (hit : ∀ x z, ∀ᶠ r : ℝ in 𝓝[>] 0, line x z r ∈ A.cell (first x z))

theorem renormalize {a b : ℝ} (ab : a < b) :
    Tendsto (fun t => (t-a)/(b-a)) (𝓝[>] a) (𝓝[>] 0) := by
  have pos := sub_pos.mpr ab
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,eventually_mem_nhdsWithin.mono fun t ht => div_pos (sub_pos.mpr ht) pos⟩
  simpa using ((tendsto_id.sub_const a).div_const (b-a) :
    Tendsto (fun t => (t-a)/(b-a)) (𝓝 a) (𝓝 ((a-a)/(b-a)))).mono_left
      (show 𝓝[>] a ≤ 𝓝 a from nhdsWithin_le_nhds)

include D hit in
theorem interior (x z : T) {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) :
    ∀ᶠ t in 𝓝[>] a, line x z t ∈ A.cell (first (line x z a) (line x z b)) := by
  have h := renormalize ab
  have u : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,ab.le.trans hb⟩
  have v : b ∈ Set.Icc (0:ℝ) 1 := ⟨ha.trans ab.le,hb⟩
  filter_upwards [h.eventually (hit (line x z a) (line x z b)),h.eventually Patch.small_pos]
    with t ht pos
  rw [D.portion x z a u b v _ ⟨pos.1.le,pos.2.le⟩,div_mul_cancel₀ _ (sub_pos.mpr ab).ne',
    add_sub_cancel] at ht
  exact ht

include D hit in
theorem starts (x z : T) : A.face x (first x z) := by
  have h : Tendsto (line x z) (𝓝[>] 0) (𝓝 x) := by
    have k := (D.cont x z 0 (Set.left_mem_Icc.mpr zero_le_one)).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 from by
        apply le_inf nhdsWithin_le_nhds
        exact le_principal_iff.mpr (Patch.small_pos.mono fun _ hp => ⟨hp.1.le,hp.2.le⟩))
    rwa [D.start] at k
  exact isClosed_closure.mem_of_frequently_of_tendsto
    ((hit x z).frequently.mono fun _ ht => subset_closure ht) h

include D hit in
theorem first_germs (whole : A.WholeFaces) (near : ∀ x z, first x z ∈ seg x z) :
    FirstGerms A seg first := by
  refine ⟨near,D.starts hit,?_⟩
  intro a z y hy
  rw [D.range] at hy
  obtain ⟨s,hs,rfl⟩ := hy
  refine traverse a _ z (line a z) hs.1 (D.start _ _) rfl
    ((D.cont a z).mono (Set.Icc_subset_Icc le_rfl hs.2)) whole
    (fun _ _ => D.starts hit _ _) ?_ (fun _ ht => D.interior hit a z ht.1 ht.2 hs.2)
  intro r hr
  have k := D.interior hit a z hr.1 (hr.2.trans_le hs.2) le_rfl
  rw [D.finish] at k
  obtain ⟨t,ht,ht'⟩ := ((D.interior hit a z hr.1 hr.2 hs.2).and k).exists
  exact (A.same ht).symm.trans (A.same ht')

end Segments
end CuspidalInduction
