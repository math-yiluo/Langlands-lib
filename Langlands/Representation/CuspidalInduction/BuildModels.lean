import Langlands.Representation.CuspidalInduction.BuildPair

/-! Assemble the two flat models at the level of subgroups, before
specializing to the translated KP filtrations. -/
noncomputable section
namespace CuspidalInduction.CutStep
open Langlands CategoryTheory Langlands.Parahoric Langlands.SmoothRep
open scoped NNReal
universe uk
variable {κ : Type uk} [Field κ]
universe u v a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} {A : CutStep π T X I b} {x : T}
    {U Q : Subgroup G}

theorem build_models (i : A.incident x) (P : FlatModel (A.atDepth b))
    (Z : FlatModel (A.atDepth s)) (u : P.U = A.U i.val) (q : P.Q = A.Q i.val)
    (sub : Z.pts ⊆ P.pts) (point : x ∈ Z.pts)
    (inside : A.region (A.top i.val) ⊆ P.pts) (cover : A.covers P.pts P.U P.Q)
    {L : Subgroup G} (compL : CompactSpace L) (h : P.L ≤ L)
    (D : ∀ z ∈ P.pts, AtPoint (A.K z s) L P.U P.Q)
    (B : AtPoint Z.L L P.U P.Q)
    (test : ∀ z ∈ Z.pts, let K := A.K z s
                         CompatibleGroups (P.U ⊓ K) (P.Q ⊓ K)
                           ((Z.U ⊓ K) ⊔ (P.U ⊓ Z.L)) ((Z.Q ⊓ K) ⊔ (P.Q ⊓ Z.L))) :
    ∃ S : A.SmallerFlat s i Z.U Z.Q, S.before = P ∧ S.afterCut = Z := by
  cases P with
  | mk pts H W R ch E =>
    change W = A.U i.val at u
    change R = A.Q i.val at q
    subst W R
    exact build_pair (s := s) (L := L) (H := H) (J := Z.L) i sub point inside cover
      compL ch Z.compact h D E Z.atPt B test

end CuspidalInduction.CutStep
