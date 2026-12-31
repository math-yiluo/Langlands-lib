import Langlands.Representation.CuspidalInduction.FiniteCells
/-! On the finite convex charts, the rank of a carrier is the affine
dimension of its closed face. This definition is invariant under the
apartment identifications and strictly increases along proper faces. -/
noncomputable section
namespace CuspidalInduction
open Langlands.Topology.Polyhedral
universe u v w
variable {X : Type u} [PartialOrder X] {T : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {cell : T → X} {line : T → T → ℝ → T}

theorem face_strict {K : Langlands.Topology.Polyhedral.Complex E} {F B : K.Face}
    (h : F < B) : F.dim < B.dim := by
  by_contra! hle
  have le : F.val ⊆ B.val := h.le
  have eq := Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ le) hle
  obtain ⟨x,hx⟩ := F.region_nonempty
  have full : affineSpan ℝ F.val = affineSpan ℝ B.val := by
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    · rwa [direction_affineSpan,direction_affineSpan]
    · exact ⟨x,subset_affineSpan _ _ (F.region_subset hx)⟩
    · exact affineSpan_mono _ le
  apply h.not_ge
  intro y hy
  have mem : y ∈ affineSpan ℝ F.val := full.symm ▸ subset_affineSpan ℝ _ hy
  obtain ⟨z,hz,openSeg⟩ := extend_segment hx mem
  exact (Complex.Face.extreme h.le).left_mem_of_mem_openSegment hy (le hz)
    (F.region_subset hx) openSeg

namespace Patches
variable (A : Patches cell line E)

include A in
theorem rank_exists (p : X) :
    ∃ n : ℕ, ∀ M ∈ A.pieces, ∀ F : M.K.Face, M.label F = p → F.dim = n := by
  obtain ⟨M,hM,⟨F,rfl⟩,_⟩ := A.together p p
  exact ⟨F.dim,A.dimension M hM F⟩

def rank (p : X) := (A.rank_exists p).choose

theorem rank_eq (M : OldPatch cell line E) (hm : M ∈ A.pieces) (F : M.K.Face) :
    A.rank (M.label F) = F.dim := ((A.rank_exists _).choose_spec M hm F rfl).symm

theorem bounded (p : X) : A.rank p ≤ Module.finrank ℝ E := by
  obtain ⟨M,hM,⟨F,rfl⟩,_⟩ := A.together p p
  rw [A.rank_eq M hM F]
  exact Submodule.finrank_le _

theorem strict : StrictMono A.rank := by
  intro p q h
  obtain ⟨M,hM,⟨F,rfl⟩,⟨B,rfl⟩⟩ := A.together p q
  rw [A.rank_eq M hM F,A.rank_eq M hM B]
  exact face_strict (M.label.lt_iff_lt.mp h)

theorem zero (whole : A.Whole) {p : X} (h : A.rank p = 0) :
    {z | cell z = p}.Subsingleton := by
  apply A.vertex whole
  intro q hq
  by_contra ne
  have := A.strict (lt_of_le_not_ge hq ne)
  exact Nat.not_lt_zero _ (h ▸ this)

variable [TopologicalSpace T] [T2Space T]
    (whole : A.Whole) (cont : ∀ M ∈ A.pieces, ContinuousOn M.f M.K.support)

include whole cont in
theorem closure_le {x : T} {p : X} (hx : x ∈ closure {t | cell t = p}) : cell x ≤ p := by
  obtain ⟨M,hM,⟨F,rfl⟩,_⟩ := A.together p p
  have closed : IsClosed (M.f '' F.val) :=
    (F.compact.image_of_continuousOn ((cont _ hM).mono F.subset_support)).isClosed
  have le : {t | cell t = M.label F} ⊆ M.f '' F.val := by
    intro t ht
    obtain ⟨v,hv,e⟩ := whole M hM F t ht
    exact ⟨v,F.region_subset hv,e⟩
  obtain ⟨v,hv,rfl⟩ := closure_minimal le closed hx
  obtain ⟨B,hb⟩ := Complex.mem_support.mp (F.subset_support hv)
  rw [M.cells B v hb]
  exact M.label.monotone (Complex.Face.le_of_mem hb hv)

omit [PartialOrder X] [T2Space T] in
theorem regions_finite (fin : FiniteCells cell) :
    LocallyFinite fun c : Set.range (fun z => {t | cell t = cell z}) => c.val := by
  let r := fun z => {t | cell t = cell z}
  let f : Set.range r → X := fun c => cell c.property.choose
  have eq (c : Set.range r) : c.val = {t | cell t = f c} := c.property.choose_spec.symm
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [eq a,eq b,h]
  exact (LocallyFinite.comp_injective fin inj).subset fun c => (eq c).subset

def strata (whole : A.Whole) (cont : ∀ M ∈ A.pieces, ContinuousOn M.f M.K.support)
    (fin : FiniteCells cell) : Strata T where
  cell x := {t | cell t = cell x}
  grade x := A.rank (cell x)
  inside _ := rfl
  same := by intro x y h; change cell y = cell x at h; rw [h]
  rank := by intro x y h; exact congrArg A.rank h
  bounded := ⟨Module.finrank ℝ E,fun t => A.bounded (cell t)⟩
  vertex _ h := A.zero whole h
  finite := regions_finite fin
  frontier x y h := by
    rcases (A.closure_le whole cont h).eq_or_lt with e|lt
    · left; rw [e]
    exact Or.inr (A.strict lt)

end Patches
namespace Patches
variable {T : Type v} [TopologicalSpace T] [T2Space T]
    {X : Type u} [PartialOrder X] {cell : T → X} {line : T → T → ℝ → T}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Patches cell line E) (whole : A.Whole) (cont : ∀ M ∈ A.pieces, ContinuousOn M.f M.K.support)

include A whole cont in
omit [T2Space T] in
theorem le_closure {x : T} {y : X} (le : cell x ≤ y) : x ∈ closure {t | cell t = y} := by
  obtain ⟨M,hM,⟨B,hB⟩,⟨C,rfl⟩⟩ := A.together (cell x) y
  obtain ⟨v,hv,e⟩ := whole M hM B x hB.symm
  have sub : B ≤ C := M.label.le_iff_le.mp (hB.le.trans le)
  rw [← e]
  refine ((cont M hM v (B.subset_support (B.region_subset hv))).mono
    (C.region_subset.trans C.subset_support)).mem_closure (Complex.Face.le_iff.mp sub hv) ?_
  exact fun w hw => M.cells C w hw

theorem all_faces (fin : FiniteCells cell) : (A.strata whole cont fin).WholeFaces := by
  intro x y h t ht
  have le : cell x ≤ cell y := A.closure_le whole cont h
  exact A.le_closure whole cont ((show cell t = cell x from ht).le.trans le)

end Patches

end CuspidalInduction
