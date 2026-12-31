import Langlands.Representation.CuspidalInduction.Atomic
/-! Detecting maps between two projections using irreducibles at both
ends. No basis of the space or decomposition is fixed globally. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}
    [IsSemisimpleModule (MonoidAlgebra κ G) π.asModule]

theorem atoms_below (S : Subrepresentation π) :
    sSup {M : Subrepresentation π | IsAtom M ∧ M ≤ S} = S := by
  let e := _root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := π)
  refine le_antisymm (sSup_le fun _ h => h.2) ?_
  apply e.le_iff_le.mp
  rw [← IsSemisimpleModule.sSup_simples_le (e S)]
  refine sSup_le fun M hM => ?_
  apply e.symm_apply_le.mp
  apply le_sSup
  exact ⟨(e.symm.isAtom_iff M).mpr (isSimpleModule_iff_isAtom.mp hM.1),e.symm_apply_le.mpr hM.2⟩

theorem atom_test (S : Subrepresentation π) (W : Submodule κ V)
    (h : ∀ M : Subrepresentation π, IsAtom M → M ≤ S → M.toSubmodule ≤ W) :
    S.toSubmodule ≤ W := by
  rw [← atoms_below S,Langlands.Subrepresentation.toSubmodule_sSup]
  exact iSup₂_le fun M hm => h M hm.1 hm.2

theorem atom_witness (S : Subrepresentation π) (W : Submodule κ V)
    (h : ¬ S.toSubmodule ≤ W) :
    ∃ M : Subrepresentation π, IsAtom M ∧ M ≤ S ∧ ∃ x ∈ M, x ∉ W := by
  by_contra hn
  apply h
  apply atom_test
  exact fun M hm he x hx => by_contra fun bad => hn ⟨M,hm,he,x,hx,bad⟩

/-- On any specified nonzero vector in S, at least one retraction
onto a simple subrepresentation of S is nonzero. -/
theorem atom_projection (S : Subrepresentation π) {v : V} (hv : v ∈ S) (hn : v ≠ 0) :
    ∃ M : Subrepresentation π, IsAtom M ∧ M ≤ S ∧
      ∃ f : Module.End κ V, CommutesWith π f ∧ (∀ x, f x ∈ M) ∧ f v ≠ 0 := by
  let W := Submodule.span κ ({v} : Set V)
  let Y : Subrepresentation π := ⟨hull π ⊤ W,fun g => hull.stable π _ W g (Subgroup.mem_top _)⟩
  have sub : Y ≤ S :=
    hull.minimal π _ W (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      (fun g _ _ hw => S.apply_mem_toSubmodule g hw)
  have mem : v ∈ Y := hull.contains π ⊤ W (Submodule.subset_span (Set.mem_singleton v))
  have ne : ¬Y.toSubmodule ≤ ⊥ := fun le => hn ((Submodule.mem_bot κ).mp (le mem))
  obtain ⟨M,hm,le,x,hx,nx⟩ := atom_witness Y ⊥ ne
  obtain ⟨f,hf,into,fixes⟩ := split_sub M
  refine ⟨M,hm,le.trans sub,f,hf,into,?_⟩
  intro kill
  have hker : Y.toSubmodule ≤ f.ker := by
    refine hull.minimal π _ W (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr kill)) ?_
    intro g _ y hy
    rw [LinearMap.mem_ker,hf g,LinearMap.mem_ker.mp hy,map_zero]
  apply nx
  exact (Submodule.mem_bot κ).mpr ((fixes _ hx).symm.trans (hker (le hx)))

end CuspidalInduction
