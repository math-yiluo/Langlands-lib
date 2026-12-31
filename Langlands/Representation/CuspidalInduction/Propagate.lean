import Langlands.Representation.CuspidalInduction.FlatLabel
/-! Incidence and propagation in the original carrier. The old and new
flats are point sets, with pointwise product decompositions. At the
end the type on the smaller flat is independent of its point. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} (A : CutStep π T X I b)
    {L H J U Q : Subgroup G} [CompactSpace L] [CompactSpace H] [CompactSpace J]
    {P Z : Set T} {x : T}

local instance localSpace (x : T) (s : ℝ≥0) : CompactSpace (A.K x s) :=
  isCompact_iff_compactSpace.mp (A.compact x s)

theorem choose_incident (hs : s < b)
    (M : Subrepresentation (π.comp (A.K x s).subtype)) (simple : IsAtom M)
    (keep : M.toSubmodule ≤ A.value x s) :
    ∃ i : A.incident x, M.toSubmodule ≤ (A.R (A.top i.val)).range ∧
      M.toSubmodule ≤ (A.pair x s i.val).space := by
  rw [← A.image_new hs] at keep
  exact (A.layer x hs).choose_term (A.units x s) A.smooth M simple keep

variable (i : A.incident x)
    (D : ∀ z ∈ P, AtPoint (A.K z s) L (A.U i.val) (A.Q i.val))
    (E : ∀ z ∈ P, AtPoint (A.K z b) H (A.U i.val) (A.Q i.val))
    (hs : s < b) (h : H ≤ L)
    (inside : A.region (A.top i.val) ⊆ P)
    (choice : ∀ Y : S κ H, Y.IsIrreducible → ∀ y (hy : y ∈ A.region (A.top i.val)),
      (∃ a ∈ (E y (inside hy)).part (A.units _ _) A.smooth Y, a ∈ (A.old y).range ∧ a ≠ 0) →
      ∀ w (hw : w ∈ P), (E w hw).part (A.units _ _) A.smooth Y ≤ (A.old w).range)
    (cover : A.covers P (A.U i.val) (A.Q i.val))
    (M : Subrepresentation (π.comp (A.K x s).subtype)) (simple : IsAtom M)
    (old : M.toSubmodule ≤ (A.R (A.top i.val)).range)
    (pure : M.toSubmodule ≤ (A.pair x s i.val).space)

include hs h choice cover simple old pure in
theorem larger (hx : x ∈ P) :
    ∃ N : S κ L, N.IsIrreducible ∧ M.toSubmodule ≤ (D x hx).part (A.units _ _) A.smooth N ∧
      ∀ z (hz : z ∈ P), (D z hz).part (A.units _ _) A.smooth N ≤ A.value z s := by
  obtain ⟨N,sn,mem⟩ := (D x hx).identify (A.units _ _) A.smooth (A.pair x s i.val) rfl rfl rfl M simple pure
  exact ⟨N,sn,mem,A.incidence D E N hs h sn hx i inside M simple mem old choice cover⟩

include hs h choice cover simple old pure in
theorem propagate (sub : Z ⊆ P) (hx : x ∈ Z)
    (F : ∀ z ∈ Z, AtPoint (A.K z s) J U Q)
    {l : L ≤ J} (B : Parahoric.Pair (Subgroup.inclusion l)) (prod : B.IsProduct)
    (stages : ∀ z (hz : z ∈ Z), (D z (sub hz)).D.Compatible ((F z hz).D.stages B)) :
    ∃ N' : S κ J, N'.IsIrreducible ∧ M.toSubmodule ≤ (F x hx).part (A.units _ _) A.smooth N' ∧
      ∀ z (hz : z ∈ Z), (F z hz).part (A.units _ _) A.smooth N' ≤ A.value z s := by
  obtain ⟨N,sn,mem,all⟩ := A.larger i D E hs h inside choice cover M simple old pure (sub hx)
  have hJ := (F x hx).levi_units (A.units x s)
  have hL := (D x (sub hx)).levi_units (A.units x s)
  refine ⟨(ind B hJ).obj N,ind_irreducible B hJ hL prod N sn,?_,?_⟩
  · rw [← (D x (sub hx)).specialize (A.units _ _) (F x hx) A.smooth B prod (stages x hx) N]
    exact mem
  intro z hz
  rw [← (D z (sub hz)).specialize (A.units _ _) (F z hz) A.smooth B prod (stages z hz) N]
  exact all z (sub hz)

end CuspidalInduction.CutStep
