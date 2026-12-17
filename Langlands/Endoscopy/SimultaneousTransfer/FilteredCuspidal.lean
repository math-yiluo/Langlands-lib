import Langlands.Endoscopy.SimultaneousTransfer.Filtration

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

/-- Comparison sends cuspidal classes to fixed stable cuspidal families.
The assumed cuspidal lifting gives the reverse inclusion. -/
theorem filteredCuspidal : FilteredCuspidalStatement.{u,v,w} := by
  intro D L T U hcomp hlift
  refine le_antisymm ?_ hlift
  rintro _ ⟨x, hx, rfl⟩
  have hconstant (p : D.Proper) : D.constant p x = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx p)
  apply Submodule.mem_pi.mpr
  intro e _
  refine ⟨⟨(Submodule.mem_iInf _).mpr ?_, (Submodule.mem_iInf _).mpr ?_⟩, ?_⟩
  · intro r
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (L.proper e r)
    apply LinearMap.mem_ker.mpr
    rw [hcomp.relevant x e r, hcomp.levi x p _ hp, hconstant p, map_zero]
  · exact fun r => LinearMap.mem_ker.mpr (hcomp.irrelevant x e r)
  · rw [← hcomp.top x]
    exact hcomp.invariant x (D.top e)

end Langlands.Endoscopy.SimultaneousTransfer
