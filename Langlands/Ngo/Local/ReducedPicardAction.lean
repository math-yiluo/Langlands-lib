import Langlands.GroupScheme.Loop.SpringerPicardAction
import Langlands.AlgebraicGeometry.IndSchemePresentation.Reduction

/-! # The group law and action on scheme reductions -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

/-- A Picard action induces a commutative group scheme and a scheme action
on the given reductions over a perfect field, with the same laws on affine tests. -/
def ReducedPicardActionStatement : Prop :=
  ∀ {k : Type u} [Field k] [PerfectField k]
    {P : CommAlgCat.{u} k ⥤ CommGrpCat.{u+1}} {F : CommAlgCat.{u} k ⥤ Type (u+1)}
    (a : Picard.FunctorAction (k := CommRingCat.of k) P F)
    {N : IndSchemePresentation (k := CommRingCat.of k) (P ⋙ forget CommGrpCat)}
    {M : IndSchemePresentation (k := CommRingCat.of k) F}
    (R : N.Reduction) (U : M.Reduction),
    ∃ _g : GrpObj R.X, IsCommMonObj R.X ∧
      ∃ α : SchemeAction (Grp.mk R.X) U.X, ∀ A : CommAlgCat.{u} k,
        ∃ e : affinePoints (Grp.mk R.X) A →* P.obj A,
          (∀ j, e j = R.points A j) ∧
          ∀ j x, U.points A (α.act j x) = (a.action A).smul (e j) (U.points A x)

end Langlands.Ngo.Local
