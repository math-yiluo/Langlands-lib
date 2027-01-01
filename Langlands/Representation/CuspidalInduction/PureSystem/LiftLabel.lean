import Langlands.Representation.CuspidalInduction.PureSystem.ReadAtoms
import Langlands.Representation.CuspidalInduction.Subfactors

/-! Lifting a label over a relatively open subgroup. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open Langlands.Induction
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Only relative openness is required, as for a pair of compact Levi subgroups. -/
theorem lift_label {H J : Subgroup G} [CompactSpace J] (h : H ≤ J)
    (o : IsOpen (H.subgroupOf J : Set J)) (uJ : InvertibleProOrder κ J)
    {Y : S κ H} (sy : Y.IsIrreducible) :
    ∃ N : S κ J, N.IsIrreducible ∧ Appears Y (restr h N) := by
  let U := H.subgroupOf J
  let σ : Representation κ U Y := Y.representation.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
  have s : IsSmooth σ := isSmooth_comp _
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) Y.isSmooth
  let X := SmoothRep.of (compactInduced U σ) (compactInduced_smooth U σ)
  let f := unitMap U o σ s
  let _ := Blocks.nontrivial sy
  obtain ⟨v,nz⟩ := exists_ne (0 : Y)
  have ne : f v ≠ 0 := by
    intro t
    have a := eval_unitFunction_one U o σ s v
    change eval U σ (f v).1 1 = v at a
    rw [t] at a
    exact nz a.symm
  let _ : IsSemisimpleModule (MonoidAlgebra κ J) X.representation.asModule :=
    SmoothMaschke.isSemisimpleModule uJ X.representation X.isSmooth
  obtain ⟨A,ha,_,p,hp,into,hit⟩ := atom_projection (⊤ : Subrepresentation X.representation)
    (v := f v) Submodule.mem_top ne
  let a : Y ⟶ restr h X := ofHom {
    toLinearMap := f.toLinearMap
    isIntertwining' i := f.isIntertwining' ((Subgroup.subgroupOfEquivOfLe h).symm i) }
  let b : restr h X ⟶ restr h (X.subrepresentation A) := ofHom {
    toLinearMap := p.codRestrict A.toSubmodule into
    isIntertwining' i := LinearMap.ext fun x => Subtype.ext (hp (Subgroup.inclusion h i) x) }
  exact ⟨_,Components.simple_piece X A ha,a ≫ b,v,fun eq => hit (congrArg Subtype.val eq)⟩

end CuspidalInduction.LocalCenter
