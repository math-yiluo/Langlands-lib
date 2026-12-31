import Langlands.Representation.CuspidalInduction.CommonCuts

/-! Depth and projection data of the recursion with the auxiliary cuts
allowed to vary at each step. Comparison does not require the two lists
to agree or even to be nested. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type (max u uk)} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}
    {D : Geometry G T}

structure StageData (D : Geometry G T) (π : Representation κ G V) where
  now : ℝ≥0
  cuts : List ℝ≥0
  stage : Stage D π now cuts

namespace StageData

/-- At dimension zero continue constantly. In positive dimension take the
least trial level and its purification, with any carrier list for the result. -/
def Next (F B : StageData D π) : Prop :=
  (F.stage.dim = 0 ∧ B.now = F.now ∧ B.stage.P = F.stage.P) ∨
  (0 < F.stage.dim ∧ IsLeast F.stage.cut.levels B.now ∧
    ∃ h : B.now < F.now, B.stage.P = F.stage.cut.purified h)

def Linked (F : StageData D π) (E : StageData D σ) (a : CompactEquiv π σ) : Prop :=
  F.now = E.now ∧ ∀ x v, a.lin (F.stage.P x v) = E.stage.P x (a.lin v)

variable {F B : StageData D π} {E R : StageData D σ} {a : CompactEquiv π σ}
    (ret : D.Retains)

include ret
theorem Linked.compare (h : F.Linked E a) :
    F.stage.dim = E.stage.dim ∧ F.stage.cut.levels = E.stage.cut.levels ∧
    F.stage.cut.first = E.stage.cut.first ∧
    ∀ s (sf : s < F.now) (se : s < E.now) x v,
      a.lin (F.stage.cut.purified sf x v) = E.stage.cut.purified se x (a.lin v) := by
  obtain ⟨b,l,f⟩ := F
  obtain ⟨d,m,e⟩ := E
  obtain ⟨same,t⟩ := h
  change b = d at same
  subst d
  obtain ⟨eq,s,r,p⟩ := f.common_cuts e ret a t
  exact ⟨eq,s,r,fun z hz _ => p z hz⟩

theorem Linked.next (h : F.Linked E a) (f : F.Next B) (e : E.Next R) : B.Linked R a := by
  obtain ⟨dim,levels,_,p⟩ := h.compare ret
  rcases f with ⟨z,b,c⟩|⟨nz,k,s,t⟩
  · rcases e with ⟨_,d,j⟩|⟨nz,_⟩
    · exact ⟨b.trans (h.1.trans d.symm),by rw [c,j]; exact h.2⟩
    exact (nz.ne' (dim.symm.trans z)).elim
  rcases e with ⟨z,_⟩|⟨_,q,o,u⟩
  · exact (nz.ne' (dim.trans z)).elim
  rw [levels] at k
  have eq := k.unique q
  refine ⟨eq,?_⟩
  rw [t,u]
  have aux (x y : ℝ≥0) (same : x = y) (hx : x < F.now) (hy : y < E.now) :
      ∀ z v, a.lin (F.stage.cut.purified hx z v) = E.stage.cut.purified hy z (a.lin v) := by
    subst y
    exact p x hx hy
  exact aux _ _ eq s o

theorem parallel (P : ℕ → StageData D π) (Q : ℕ → StageData D σ)
    (start : (P 0).Linked (Q 0) a)
    (nextP : ∀ n, (P n).Next (P (n+1))) (nextQ : ∀ n, (Q n).Next (Q (n+1))) (n : ℕ) :
    (P n).Linked (Q n) a := by
  induction n with
  | zero => exact start
  | succ n ih => exact ih.next ret (nextP n) (nextQ n)

end StageData
end CuspidalInduction
