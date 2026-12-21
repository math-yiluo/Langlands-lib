import Langlands.Endoscopy.Weighted.CoverLieSplitting
import Langlands.Endoscopy.Weighted.CoverLieLattice
import Mathlib.LinearAlgebra.Projection

/-! # The Lie projection to the simply connected derived cover -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- Projection along the Lie centre preserves the hyperspecial lattice test
on topologically nilpotent tangents. -/
theorem coverLieProjection : CoverLieProjectionStatement.{u} := by
  intro F _ _ _ _ _ G D H _ _ d π h M N hM hN hm he hb
  obtain ⟨ih⟩ := hm
  have hG : IsConnectedReductive G :=
    (hM.isConnectedReductive_algebraMap F).of_iso M.genericIso.symm
  obtain ⟨hi, hd⟩ := CoverDifferential.properties h
  let f := Lie.targetMapLinear (π ≫ d) F
  let C : Submodule F (Space G) := LieAlgebra.center F (Space G)
  have hc : IsCompl (LinearMap.range f) C := CoverDifferential.complement hG h
  let p := LinearMap.linearProjOfIsCompl C f hi hc
  have hleft (Y : Space H) : p (f Y) = Y := LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ _
  have hker (X : Space G) : p X = 0 ↔ ∀ Y : Space G, ⁅X, Y⁆ = 0 := by
    rw [← LinearMap.mem_ker, LinearMap.ker_linearProjOfIsCompl]
    refine (LieModule.mem_maxTrivSubmodule F (Space G) (Space G) X).trans ?_
    exact forall_congr' fun Y => by rw [← lie_skew, neg_eq_zero]
  refine ⟨p, hleft, hker, ?_, ?_⟩
  · intro g X
    obtain ⟨Y, hY⟩ := hd g X
    change f Y = _ at hY
    change g • X - f (p (g • X)) = X - f (p X)
    have eg : g • X = f Y + X := sub_eq_iff_eq_add.mp hY.symm
    rw [eg, map_add, hleft, map_add]
    abel
  · intro X ht
    have hz : ∀ Y : Space G, ⁅X - f (p X), Y⁆ = 0 := by
      apply (hker _).mp
      rw [map_sub, hleft, sub_self]
    exact CoverDifferential.lattice_iff hG h.isSimplyConnectedCover.isSimplyConnected hM hN
      hb hi ih he hz ht

end Langlands.Endoscopy.Weighted.RationalLie
