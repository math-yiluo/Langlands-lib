import Langlands.Ngo.Hitchin.DiscParameterDegree
import Langlands.Ngo.Hitchin.DiscLoopClassProof

/-! # Computing the component of a cocharacter of a point parameter -/

noncomputable section
universe u w t
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

/-- Evaluation on a parameter computes lattice degree after a change of group. -/
theorem discParameter : DiscParameterStatement.{u,w,t} := by
  intro k _ _ X Z _ _ _ _ _ _ _ p _ _ _ K D v d y hy hp J _ _ E
  refine ⟨d.exists_parameter p E y hy hp, ?_⟩
  intro u hu I _ N _ B G H _ _ _ _ _ _ U b j q x P hP n a he
  obtain ⟨c⟩ := discLoopClass X D v d
  have hdeg := d.parameter_degree p E c hp hu
  rw [← c.computes G x P hP, ← c.natural j x]
  change (c.value H (d.changeGroup j x)).toAdd = _
  rw [he, map_mul, c.integral, mul_one]
  rw [c.natural (U.column b n ≫ q) u, picardComponentsMap_comp]
  apply congrArg (picardComponentsMap X q)
  apply (U.latticeDegree (E.modificationDegree p) b).injective
  rw [U.latticeDegree_column, hdeg, one_zsmul, AddEquiv.apply_symm_apply]

end Langlands.Ngo.Hitchin
