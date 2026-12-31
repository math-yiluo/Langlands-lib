import Langlands.Representation.CuspidalInduction.ChooseFirst
import Langlands.Representation.CuspidalInduction.RankCompare
/-! A relatively open patch of a face has the full affine span of
the face. Also used when comparing support along an apartment segment. -/
noncomputable section
namespace CuspidalInduction
open Langlands.Topology.Polyhedral Filter Topology AffineMap
universe u v w
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K L : Langlands.Topology.Polyhedral.Complex E} {T : Type v} [TopologicalSpace T]

omit [FiniteDimensional ℝ E] in
theorem end_in_span {x z : E} {S : Set E} (hx : x ∈ S)
    (starts : ∀ᶠ r : ℝ in 𝓝[>] 0, lineMap x z r ∈ S) :
    z ∈ affineSpan ℝ S := by
  obtain ⟨r,h,hr,_⟩ := (starts.and Patch.small_pos).exists
  have e := lineMap_mem r⁻¹ (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ h)
  rwa [lineMap_lineMap_right,inv_mul_cancel₀ hr.ne',lineMap_apply_one] at e

theorem start_cont {F : K.Face} {x z : E} {f : E → T}
    (cont : ContinuousWithinAt f K.support x)
    (hx : x ∈ F.region) (hz : z ∈ F.val) :
    Tendsto (fun r : ℝ => f (lineMap x z r)) (𝓝[>] 0) (𝓝 (f x)) := by
  apply cont.tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Patch.small_pos.mono fun r h => F.subset_support
    (F.region_subset (F.openSegment_subset_region hx hz (lineMap_mem_openSegment ℝ x z h)))⟩
  simpa only [lineMap_apply_zero] using
    ((lineMap_continuous (p := x) (q := z)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds

theorem local_dimension (F : K.Face) (B : L.Face) {f : E → T}
    (cont : ContinuousOn f K.support) {x : E}
    (hx : x ∈ F.region) (hb : x ∈ B.region)
    (patch : ∀ᶠ y in 𝓝 (f x), ∀ t ∈ F.region, f t = y → t ∈ B.region) :
    F.dim ≤ B.dim := by
  have sub : F.val ⊆ affineSpan ℝ B.val := by
    intro z hz
    apply end_in_span (B.region_subset hb)
    have tend := start_cont (cont x (F.subset_support (F.region_subset hx))) hx hz
    filter_upwards [tend.eventually patch,Patch.small_pos] with r hr hc
    exact B.region_subset (hr _ (F.openSegment_subset_region hx hz
      (lineMap_mem_openSegment ℝ x z hc)) rfl)
  have le : affineSpan ℝ F.val ≤ affineSpan ℝ B.val := affineSpan_le.mpr sub
  have d := AffineSubspace.direction_le le
  rw [direction_affineSpan,direction_affineSpan] at d
  exact Submodule.finrank_mono d

universe a

namespace Patches
variable {X : Type u} [PartialOrder X] {Y : Type a} [PartialOrder Y]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {c : T → X} {d : T → Y} {line : T → T → ℝ → T}
    (A : Patches c line E) (B : Patches d line E)

/-- A patch around the point common to the two subdivisions. -/
def Common : Prop :=
  ∀ x, ∃ M ∈ A.pieces, c x ∈ Set.range M.label ∧
    ∃ N ∈ B.pieces, M.K.support ⊆ N.K.support ∧ Set.EqOn M.f N.f M.K.support

variable [T2Space T]
    (wa : A.Whole) (ca : ∀ M ∈ A.pieces, ContinuousOn M.f M.K.support) (fa : FiniteCells c)
    (wb : B.Whole) (cb : ∀ N ∈ B.pieces, ContinuousOn N.f N.K.support) (fb : FiniteCells d)

theorem rank_bound (common : A.Common B) :
    (A.strata wa ca fa).RankBound (B.strata wb cb fb) := by
  intro x h
  obtain ⟨M,hM,⟨F,e⟩,N,hN,sub,eq⟩ := common x
  obtain ⟨u,hu,rfl⟩ := wa M hM F x e.symm
  have uin := F.subset_support (F.region_subset hu)
  obtain ⟨H,hh⟩ := Complex.mem_support.mp (sub uin)
  have f : N.label H = d (M.f u) := (N.cells H u hh).symm.trans (congrArg d (eq uin).symm)
  change A.rank (c (M.f u)) ≤ B.rank (d (M.f u))
  rw [← e,← f,A.rank_eq M hM F,B.rank_eq N hN H]
  refine local_dimension F H (ca M hM) hu hh ?_
  filter_upwards [h] with y hy
  rintro t ht rfl
  have ht' := F.subset_support (F.region_subset ht)
  obtain ⟨I,hi⟩ := Complex.mem_support.mp (sub ht')
  have e' : d (M.f t) = d (M.f u) := hy ((M.cells F t ht).trans e)
  have hi' : N.label I = N.label H :=
    (N.cells I t hi).symm.trans ((congrArg d (eq ht').symm).trans (e'.trans f.symm))
  exact N.label.injective hi' ▸ hi

theorem refinement (common : A.Common B) (back : B.Common A)
    (sub : ∀ x y, d y = d x → c y = c x) :
    (A.strata wa ca fa).Refined (B.strata wb cb fb) :=
  Strata.subdivide _ _ (fun x y => sub x y) (B.rank_bound A wb cb fb wa ca fa back)
    (A.rank_bound B wa ca fa wb cb fb common)

end Patches
end CuspidalInduction
