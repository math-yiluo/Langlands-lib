import Langlands.Representation.CuspidalInduction.MoveSimple
/-! A common set of pointwise geometric data for the passage from an
incident old flat to a smaller one, including a line. The old
representation-theoretic transport is a separate hypothesis. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} {A : CutStep π T X I b} {x : T}
    {U Q : Subgroup G}

structure SmallerFlat (A : CutStep π T X I b) (s : ℝ≥0) {x : T} (i : A.incident x)
    (U Q : Subgroup G) where
  P : Set T
  Z : Set T
  sub : Z ⊆ P
  point : x ∈ Z
  inside : A.region (A.top i.val) ⊆ P
  cover : A.covers P (A.U i.val) (A.Q i.val)
  L : Subgroup G
  H : Subgroup G
  J : Subgroup G
  compL : CompactSpace L
  compH : CompactSpace H
  compJ : CompactSpace J
  h : H ≤ L
  l : L ≤ J
  D : ∀ z ∈ P, AtPoint (A.K z s) L (A.U i.val) (A.Q i.val)
  E : ∀ z ∈ P, AtPoint (A.K z b) H (A.U i.val) (A.Q i.val)
  F : ∀ z ∈ Z, AtPoint (A.K z s) J U Q
  B : Parahoric.Pair (Subgroup.inclusion l)
  prod : B.IsProduct
  stages : ∀ z (hz : z ∈ Z), (D z (sub hz)).D.Compatible ((F z hz).D.stages B)

namespace SmallerFlat
variable {i : A.incident x} (R : A.SmallerFlat s i U Q)
attribute [local instance] SmallerFlat.compL SmallerFlat.compH SmallerFlat.compJ
local instance compactK (A : CutStep π T X I b) (x : T) (s : ℝ≥0) : CompactSpace (A.K x s) :=
  isCompact_iff_compactSpace.mp (A.compact x s)

variable [T2Space G] [TotallyDisconnectedSpace G]

def OldTransport : Prop :=
  ∀ Y : S κ R.H, Y.IsIrreducible → ∀ y (hy : y ∈ A.region (A.top i.val)),
    (∃ a ∈ (R.E y (R.inside hy)).part (A.units _ _) A.smooth Y, a ∈ (A.old y).range ∧ a ≠ 0) →
    ∀ w (hw : w ∈ R.P), (R.E w hw).part (A.units _ _) A.smooth Y ≤ (A.old w).range

variable
    (M : Subrepresentation (π.comp (A.K x s).subtype)) (simple : IsAtom M)
    (old : M.toSubmodule ≤ (A.R (A.top i.val)).range)
    (pure : M.toSubmodule ≤ (A.pair x s i.val).space)

include R simple pure in
theorem direction :
    ∃ w ∈ M, w ∈ fixedVectors π (U ⊓ A.K x s) ∧ w ≠ 0 := by
  let D := R.D x (R.sub R.point)
  let F := R.F x R.point
  obtain ⟨N,sn,h⟩ := D.identify (A.units _ _) A.smooth (A.pair x s i.val) rfl rfl rfl M simple pure
  rw [D.specialize (A.units x s) F A.smooth R.B R.prod (R.stages x R.point) N] at h
  exact (F.occurrence (A.units _ _) A.smooth _ (ind_irreducible R.B (F.levi_units (A.units x s)) (D.levi_units (A.units x s)) R.prod N sn) M simple h).1

include simple old pure in
theorem spread (hs : s < b) (choice : R.OldTransport) :
    ∃ N : S κ R.J, N.IsIrreducible ∧ M.toSubmodule ≤ (R.F x R.point).part (A.units _ _) A.smooth N ∧
      ∀ z (hz : z ∈ R.Z), (R.F z hz).part (A.units _ _) A.smooth N ≤ A.value z s :=
  A.propagate i R.D R.E hs R.h R.inside choice R.cover M simple old pure
    R.sub R.point R.F R.B R.prod R.stages

end SmallerFlat
end CuspidalInduction.CutStep
