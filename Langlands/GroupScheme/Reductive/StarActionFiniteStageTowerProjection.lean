import Langlands.GroupScheme.Reductive.StarActionFiniteStageTower

/-! # Projection from an iterated base change of a group scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.StarActionFiniteStage

/-- Projection to the original group after the inverse tower comparison. -/
theorem groupTowerIsoOf_inv_projection {S U V : Scheme.{u}} (b : U ⟶ S)
    (j : V ⟶ U) (c : V ⟶ S) (hc : j ≫ b = c) (H : GroupScheme S) :
    (groupTowerIsoOf b j c hc H).inv.hom.hom.left ≫ pullback.fst H.X.hom c =
      pullback.fst ((GroupScheme.baseChange b).obj H).X.hom j ≫ pullback.fst H.X.hom b := by
  subst c
  rw [groupTowerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact baseChangeCompIso_inv_fst b j H

end Langlands.GroupScheme.StarActionFiniteStage
