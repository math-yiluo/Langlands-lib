import Langlands.Representation.CuspidalInduction.FrameStages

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

theorem build_pair (i : A.incident x) {P Z : Set T} (sub : Z ⊆ P) (point : x ∈ Z)
    (inside : A.region (A.top i.val) ⊆ P) (cover : A.covers P (A.U i.val) (A.Q i.val))
    {L H J : Subgroup G} (compL : CompactSpace L) (compH : CompactSpace H)
    (compJ : CompactSpace J) (h : H ≤ L)
    (D : ∀ z ∈ P, AtPoint (A.K z s) L (A.U i.val) (A.Q i.val))
    (E : ∀ z ∈ P, AtPoint (A.K z b) H (A.U i.val) (A.Q i.val))
    (F : ∀ z ∈ Z, AtPoint (A.K z s) J U Q)
    (B : AtPoint J L (A.U i.val) (A.Q i.val))
    (test : ∀ z ∈ Z, let K := A.K z s
                     let W := A.U i.val
                     let R := A.Q i.val
                     CompatibleGroups (W ⊓ K) (R ⊓ K)
                       ((U ⊓ K) ⊔ (W ⊓ J)) ((Q ⊓ K) ⊔ (R ⊓ J))) :
    ∃ S : A.SmallerFlat s i U Q,
      S.before = ⟨P,H,A.U i.val,A.Q i.val,compH,E⟩ ∧
      S.afterCut = ⟨Z,J,U,Q,compJ,F⟩ := by
  exact ⟨⟨P,Z,sub,point,inside,cover,L,H,J,compL,compH,compJ,h,B.sub,D,E,F,B.D,B.product,
    fun z hz => (D z (sub hz)).staged (F z hz) B (test z hz)⟩,rfl,rfl⟩

end CuspidalInduction.CutStep
