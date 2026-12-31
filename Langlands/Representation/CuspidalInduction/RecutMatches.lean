import Langlands.Representation.CuspidalInduction.RecutStage

/-! A finer cut only repeats terms in (6.3). Match a model on the old
top cell with the same model on a refined top cell incident to the same
boundary point, and match each refined top cell with its carrier. -/
noncomputable section
namespace CuspidalInduction.Stage
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {b : ℝ≥0} {l m : List ℝ≥0}
    (F : Stage D π b l) (E : Stage D π b m)
    (fine : (D.grid b l).Finer (D.grid b m)) (same : F.P = E.P)

include fine same

theorem match_finer : F.cut.Matches E.cut (LinearEquiv.refl κ V) := by
  refine ⟨fun _ _ => rfl,rfl,fun x v => congrArg (fun P => P x v) same,?_⟩
  intro x i
  obtain ⟨y,hy,inc,top,eq⟩ := fine.strata.incident_top F.saturated i.val.1.property i.property
  have ident := ((D.grid b l).A.at_top _ i.val.1.property hy).1
  have offer : i.val.2.val ∈ (D.grid b m).C.offers ((D.grid b m).A.cell y) := by
    rw [← fine.offers y eq,ident]
    exact i.val.2.property
  have high : (D.grid b m).A.cell y ∈ E.top := by
    unfold Stage.top
    rw [← same]
    exact top
  let j : E.Index := ⟨⟨_,high⟩,⟨i.val.2.val,offer⟩⟩
  exact ⟨⟨j,inc⟩,rfl,rfl,y,hy,(D.grid b m).A.inside y⟩

theorem match_carrier : E.cut.Matches F.cut (LinearEquiv.refl κ V) := by
  refine ⟨fun _ _ => rfl,rfl,fun x v => congrArg (fun P => P x v) same.symm,?_⟩
  intro x i
  let y := E.base i.val.1
  have hy : y ∈ i.val.1.val := E.base_mem i.val.1
  have hc : i.val.1.val ∈ (D.grid b m).A.top (Function.support F.P) := by
    rw [same]
    exact i.val.1.property
  obtain ⟨high,sub,eq⟩ := fine.strata.carrier_top F.saturated hc hy
  have offer : i.val.2.val ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y) := by
    rw [fine.offers y eq,((D.grid b m).A.at_top _ hc hy).1]
    exact i.val.2.property
  let j : F.Index := ⟨⟨_,high⟩,⟨i.val.2.val,offer⟩⟩
  exact ⟨⟨j,closure_mono sub i.property⟩,rfl,rfl,y,hy,(D.grid b l).A.inside y⟩

theorem equal_cuts  :
    F.cut.levels = E.cut.levels ∧ F.cut.first = E.cut.first ∧
      (∀ x s, F.cut.value x s = E.cut.value x s) ∧
      ∀ s (hs : s < b), F.cut.purified hs = E.cut.purified hs := by
  have f := F.match_finer E fine same
  have g := F.match_carrier E fine same
  refine ⟨Set.Subset.antisymm f.levels_le g.levels_le,f.first_eq g,?_,?_⟩
  · intro x s
    exact le_antisymm (fun _ hv => f.sends x s hv) (fun _ hv => g.sends x s hv)
  intro s hs
  exact funext fun x => LinearMap.ext fun v => f.commute g hs x v

end CuspidalInduction.Stage
