import Langlands.Endoscopy.SimultaneousTransfer.Filtration
import Langlands.Endoscopy.SimultaneousTransfer.ProjectionInjective

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

/-- Detection on the proper Levi layers and on the ambient cuspidal space
implies injectivity of the elliptic transfer. -/
theorem filteredInjectivity : FilteredInjectivityStatement.{u,v,w} := by
  intro D L hcov hgrade hproper T U hcomp hcusp
  apply (injective_iff_map_eq_zero T).mpr
  intro x hx
  have htop (e : D.E) : U x (D.top e) = T x e := congrFun (hcomp.top x) e
  have hmem : U x ∈ D.simultaneous := by
    refine ⟨hcomp.invariant x, ?_, ?_⟩
    · intro e r
      rw [htop e, hcomp.relevant x e r]
    · intro e r
      rw [htop e, hcomp.irrelevant x e r]
  have hu : U x = 0 := by
    have hz : D.projection ⟨U x, hmem⟩ = D.projection 0 := by
      rw [map_zero]
      exact (hcomp.top x).trans hx
    exact congrArg Subtype.val (projectionInjective D hcov hz)
  have descend (n : ℕ) : L.sourceBelow n x → L.sourceBelow 0 x := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hn
      apply ih
      apply hgrade.detect n x hn
      intro p
      apply hproper p.val p.property.1 _ (hgrade.leading n x hn p)
      intro i
      rw [← hcomp.levi x p.val i.val i.property, hu]
      rfl
  obtain ⟨N, hN⟩ := L.bounded
  have hzero := descend N fun p hp => ((hN p).not_ge hp).elim
  refine hcusp x ?_ hx
  rw [Diagram.cuspidal, Submodule.mem_iInf]
  exact fun p => LinearMap.mem_ker.mpr (hzero p (Nat.zero_le _))

end Langlands.Endoscopy.SimultaneousTransfer
