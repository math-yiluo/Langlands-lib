import Langlands.Representation.Homological.RegularExt
import Langlands.Cohomology.RightDerivedAdditive
import Langlands.Cohomology.RightDerivedLinear

/-! # Linearity of regular Ext -/

noncomputable section
open CategoryTheory
universe u v

namespace Langlands.SmoothRep

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ)

instance regularExt_additive : (regularExt.{u,v} G n).Additive :=
  AlgebraicGeometry.Modules.CechResolution.rightDerived_additive (regularHom G) n

instance regularExt_linear : (regularExt.{u,v} G n).Linear ℂ :=
  Cohomology.rightDerived_linear (regularHom G) n

/-- The complex linear pullback on regular Ext, expressed on morphisms of the
original smooth category. -/
def regularExtPullback (X Y : SmoothRep.{0,u,max u v} ℂ G) :
    (X ⟶ Y) →ₗ[ℂ] ((regularExt.{u,v} G n).obj (Opposite.op Y) ⟶
      (regularExt.{u,v} G n).obj (Opposite.op X)) :=
  let opMap : (X ⟶ Y) →ₗ[ℂ] (Opposite.op Y ⟶ Opposite.op X) := {
    toFun f := f.op
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  ((regularExt.{u,v} G n).mapLinearMap ℂ).comp opMap

end Langlands.SmoothRep
