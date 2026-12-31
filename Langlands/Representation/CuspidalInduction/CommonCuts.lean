import Langlands.Representation.CuspidalInduction.RecutMatches
import Langlands.Representation.CuspidalInduction.CompactLinked

/-! Compare two histories by retaining their union. The old projections may
be intertwined just on compact groups. The resulting comparison is for
every trial depth and for the minimum, before taking any induction step. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]

def Geometry.Retains (D : Geometry G T) : Prop :=
  ∀ b l m, l ⊆ m → (D.grid b l).Finer (D.grid b m)

namespace Stage
variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] 
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type (max u uk)} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}
    {D : Geometry G T} {b : ℝ≥0} {l m : List ℝ≥0}
    (F : Stage D π b l) (E : Stage D σ b m) (retains : D.Retains)

include retains

theorem common_cuts (a : CompactEquiv π σ) (same : ∀ x v, a.lin (F.P x v) = E.P x (a.lin v)) :
    F.dim = E.dim ∧ F.cut.levels = E.cut.levels ∧ F.cut.first = E.cut.first ∧
      ∀ s (hs : s < b) x v, a.lin (F.cut.purified hs x v) = E.cut.purified hs x (a.lin v) := by
  have f := retains b l (l ++ m) (fun _ hx => List.mem_append.mpr (.inl hx))
  have e := retains b m (l ++ m) (fun _ hx => List.mem_append.mpr (.inr hx))
  have link : (F.recut f).CompactLinked (E.recut e) a := same
  obtain ⟨lf,bf,_,pf⟩ := F.equal_cuts (F.recut f) f rfl
  obtain ⟨le,be,_,pe⟩ := E.equal_cuts (E.recut e) e rfl
  refine ⟨(F.dim_recut f).symm.trans (link.dim.trans (E.dim_recut e)),
    lf.trans ((Set.Subset.antisymm link.matches_cut.levels_le
      link.reverse.matches_cut.levels_le).trans le.symm),
    bf.trans (link.first.trans be.symm),?_⟩
  intro s hs x v
  rw [pf s hs,pe s hs]
  exact link.commute hs hs rfl x v

theorem independent (B : Stage D π b m) (same : F.P = B.P) :
    F.dim = B.dim ∧ F.cut.levels = B.cut.levels ∧ F.cut.first = B.cut.first ∧
      ∀ s (hs : s < b), F.cut.purified hs = B.cut.purified hs := by
  let id : CompactEquiv π π := ⟨LinearEquiv.refl κ V,fun _ _ _ _ _ => rfl⟩
  obtain ⟨d,lvl,r,p⟩ := F.common_cuts B retains id (fun x v => by rw [same];rfl)
  exact ⟨d,lvl,r,fun s hs => funext fun x => LinearMap.ext (p s hs x)⟩

end Stage
end CuspidalInduction
