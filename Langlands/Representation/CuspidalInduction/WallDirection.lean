import Langlands.Representation.CuspidalInduction.Crossing
/-! Geometric data for the two adjacent compact subgroups. Either the
normal direction or the direction of travel may be used. -/
noncomputable section
namespace CuspidalInduction.FlatModel
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] {T : Type v} {K : T → Subgroup G}
    {F : FlatModel K} {U Q : Subgroup G} {x y : T}

structure Direction (F : FlatModel K) {x y : T} (hx : x ∈ F.pts) (hy : y ∈ F.pts)
    (U Q : Subgroup G) where
  J : Subgroup G
  compJ : CompactSpace J
  levi : F.L ≤ J
  B : Parahoric.Pair (Subgroup.inclusion levi)
  prod : B.IsProduct
  D : AtPoint (K x) J U Q
  E : AtPoint (K y) J U Q
  start : (F.atPt x hx).D.Compatible (D.D.stages B)
  finish : (F.atPt y hy).D.Compatible (E.D.stages B)
  grow : U ⊓ K x ≤ U ⊓ K y
  shrink : Q ⊓ K y ≤ Q ⊓ K x

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [∀ z, CompactSpace (K z)] {V : Type (max u uk)} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} (units : ∀ z, InvertibleProOrder κ (K z)) (smooth : IsSmooth π) {N : S κ F.L} (sn : N.IsIrreducible)
    {hx : x ∈ F.pts} {hy : y ∈ F.pts}

def Direction.across (D : F.Direction hx hy U Q) (sn : N.IsIrreducible) :
    Across smooth (K x) (K y) U Q (units x) (units y) ((F.atPt x hx).part (units _) smooth N) ((F.atPt y hy).part (units _) smooth N) := by
  let _ := F.compact
  let _ := D.compJ
  have uJ := D.D.levi_units (units x)
  have uL := (F.atPt x hx).levi_units (units x)
  exact ⟨D.J,D.compJ,D.D,D.E,(ind D.B uJ).obj N,ind_irreducible D.B uJ uL D.prod N sn,
    (F.atPt x hx).specialize (units x) D.D smooth D.B D.prod D.start N,
    (F.atPt y hy).specialize (units y) D.E smooth D.B D.prod D.finish N,D.grow,D.shrink⟩

theorem same_part (F : FlatModel K) {x y : T} (hx : x ∈ F.pts) (hy : y ∈ F.pts)
    (e : K x = K y) (N : S κ F.L) (h : N.IsIrreducible) :
    (F.atPt x hx).part (units _) smooth N = (F.atPt y hy).part (units _) smooth N := by
  let _ := F.compact
  have le {z w : T} (hz : z ∈ F.pts) (hw : w ∈ F.pts) (eq : K z = K w) :
      (F.atPt z hz).part (units _) smooth N ≤ (F.atPt w hw).part (units _) smooth N := by
    have m (A B : Subgroup G) (ab : A = B) : MovesGroup (1 : G) A B := by
      intro a; simp [ab]
    have h₀ : leviSpace smooth F.L N ≤ (leviSpace smooth F.L N).comap (π 1) := by
      intro v hv
      change π 1 v ∈ leviSpace smooth F.L N
      simpa using hv
    have sub := (F.atPt z hz).transport (units z) (units w) (F.atPt w hw) smooth h h (m _ _ eq)
      (m _ _ (congrArg (fun J => F.U ⊓ J) eq)) (m _ _ (congrArg (fun J => F.Q ⊓ J) eq)) h₀
    intro v hv
    have hh : π 1 v ∈ (F.atPt w hw).part (units _) smooth N := sub hv
    simpa using hh
  exact le_antisymm (le hx hy e) (le hy hx e.symm)

end CuspidalInduction.FlatModel
