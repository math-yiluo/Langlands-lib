import Langlands.Representation.CuspidalInduction.StartTop
/-! Positive-depth descent with the weak and strict groups kept distinct.
No lowering argument is needed at zero. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v a d e
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b : ℝ≥0} (A : CutStep π T X I b)

structure Weak (A : CutStep π T X I b) where
  J : T → ℝ≥0 → Subgroup G
  anti : ∀ x, Antitone (J x)
  mem : ∀ x r g, g ∈ A.K x r ↔ ∃ t > r, g ∈ J x t
  left : ∀ x s, 0 < s → ∃ r < s, ∀ t, r < t → t ≤ s → J x t = J x s

def Movable (D : A.Weak) (old new : Strata T) (s : ℝ≥0) : Prop :=
  ∀ x, new.grade x = old.grade x → ∀ i, x ∈ A.region (A.top i) →
    (∃ y, A.K y s = A.K x s ∧ A.U i ⊓ D.J x s ≤ A.K y s) ∧
    (∃ y, A.K y s = A.K x s ∧ A.Q i ⊓ D.J x s ≤ A.K y s)

variable {old new : Strata T} (cover : A.tops = old.top (Function.support A.old))
    {D : A.Weak}

include cover in
theorem top_lowers {s : ℝ≥0} (hs : 0 < s)
    (move : A.Movable D old new s) {x : T} (hx : x ∈ A.active s)
    (high : old.grade x = old.dim (Function.support A.old))
    (same : new.grade x = old.grade x) :
    ∃ r < s, ∀ t, r < t → t < s → A.value x t ≠ ⊥ := by
  obtain ⟨i,hit⟩ := (A.test x s).mp hx
  have hc : A.region (A.top i.val) ∈ old.top (Function.support A.old) := by
    rw [← cover];exact ⟨i.val,rfl⟩
  have e := old.unique _ hc i.property high.ge
  obtain ⟨u,q⟩ := move x same i.val (e ▸ old.inside x)
  exact A.lowering_at (D.J x) (D.anti x) (D.mem x) (D.left _ _ hs) i hit u q

include cover in
theorem positive_drop (least : IsLeast A.levels A.first)
    (hs : 0 < A.first) (sub : old.Refined new)
    (move : A.Movable D old new A.first) :
    new.dim (A.active A.first) < old.dim (Function.support A.old) := by
  by_contra! high
  have h : (A.active A.first).Nonempty := least.1.2
  obtain ⟨x,hx,hg,same⟩ := old.top_survivor new sub (A.active_sub least.1.1) h high
  exact A.obstruction least x (A.top_lowers cover hs move hx hg same)

variable [T2Space G] [TotallyDisconnectedSpace G]
    {C : FlatCover (A.atDepth b)}
attribute [local instance] CutStep.compactK

include cover in
theorem nonempty_below (prop : C.Propagates (fun z => A.units z b) A.smooth A.old A.tops)
    (idx : A.Indexed C) (nonzero : (Function.support A.old).Nonempty) (hb : 0 < b)
    (move : A.Movable D old old b) : A.levels.Nonempty := by
  obtain ⟨x,hx,hg⟩ := old.high _ nonzero
  have top : old.cell x ∈ A.tops := by rw [cover];exact old.belongs _ hx hg
  have live := A.initial_hit prop idx top (old.inside x) hx
  exact A.start (A.top_lowers cover hb move live hg rfl)

include cover in
theorem least_level [ContinuousConstSMul G T] {B : Type e} [TopologicalSpace B] [CompactSpace B]
    (chart : B → T) (cont : Continuous chart) (meets : ∀ t, ∃ (g : G) (c : B), g • t = chart c)
    (prop : C.Propagates (fun z => A.units z b) A.smooth A.old A.tops) (idx : A.Indexed C)
    (nonzero : (Function.support A.old).Nonempty) (hb : 0 < b)
    (move : A.Movable D old old b) :
    IsLeast A.levels A.first :=
  A.attained chart cont meets (A.nonempty_below cover prop idx nonzero hb move)

end CuspidalInduction.CutStep
