import Langlands.Representation.CuspidalInduction.ChartHistory

noncomputable section
namespace CuspidalInduction
open Langlands
open scoped NNReal
universe k u t w
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type t} [TopologicalSpace T] [MulAction G T]
    {A : SmoothRep.{k,u,w} κ G} {D : Geometry G T}

/-- A history starting at zero cannot make a lower move. This separates
the entire initial spaces, including vectors beyond any given constituent. -/
theorem History.zero_disjoint (H : History D A) (hz : depth A.representation D.K = 0)
    {x y : T} (ne : x ≠ y) {v : A} (a : v ∈ fixedVectors A.representation (D.K x 0))
    (b : v ∈ fixedVectors A.representation (D.K y 0)) : v = 0 := by
  have z := (depth_preserved H.M.iso D.K).symm.trans hz
  let F := (H.data 0).stage
  have dim : F.dim = 0 := by
    rcases H.next 0 with ⟨h,_⟩ | ⟨_,_,lt,_⟩
    · exact h
    rw [H.depth0,z] at lt
    exact (not_lt_of_ge bot_le lt).elim
  have sep := separated_of_convex D.arcs (F.zero_dim dim) F.equiv F.consistent.idem
    F.consistent.convex
  have image (p : T) : (F.P p).range = fixedVectors H.M.obj.representation (D.K p 0) := by
    unfold F
    rw [H.first,CompactOpenData.image]
    change fixedVectors _ (D.K p (depth H.M.obj.representation D.K)) = _
    rw [z]
  have eq (p : T) (h : v ∈ fixedVectors A.representation (D.K p 0)) :
      F.P p (H.M.iso.toLinearEquiv v) = H.M.iso.toLinearEquiv v := by
    have hv := map_fixed H.M.iso h
    rw [← image] at hv
    obtain ⟨w,hw⟩ := hv
    rw [← hw]
    exact sep.idempotent p w
  have r := sep.orthogonal x y ne (H.M.iso.toLinearEquiv v)
  rw [eq y b,eq x a] at r
  exact H.M.iso.toLinearEquiv.map_eq_zero_iff.mp r

end CuspidalInduction
