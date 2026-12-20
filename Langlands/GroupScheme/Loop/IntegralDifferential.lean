import Langlands.GroupScheme.Loop.IntegralAction
import Langlands.GroupScheme.TorsorInverse
import Langlands.GroupScheme.Lie.RelativeKernelPresheaf
import Langlands.GroupScheme.Lie.RelativeVectorOfPoints

/-! # Differentiating an integral action in torsor coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.Framed.IntegralAction
open Langlands.GroupScheme.Lie

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {θ : J ⟶ G} {x : Framed G A} (a : IntegralAction θ x)
  {W U : Over (discSpec A).left}

/-- Express the inverse action at a torsor point as a translation by the
ambient group. At the given frame this recovers the map `θ` itself. -/
def displacement (p : W ⟶ x.P.X) (h : W ⟶ (discGroup J A).X) : W ⟶ (discGroup G A).X :=
  x.P.difference p (a.action.act h⁻¹ p)

theorem displacement_one (p : W ⟶ x.P.X) : a.displacement p 1 = 1 := by
  apply x.P.difference_eq
  rw [inv_one, SchemeAction.act_one, one_smul]

theorem displacement_comp (f : U ⟶ W) (p : W ⟶ x.P.X) (h : W ⟶ (discGroup J A).X) :
    f ≫ a.displacement p h = a.displacement (f ≫ p) (f ≫ h) := by
  rw [displacement, x.P.comp_difference, SchemeAction.naturality, GrpObj.comp_inv]
  rfl

theorem displacement_smul (g : W ⟶ (discGroup G A).X)
    (p : W ⟶ x.P.X) (h : W ⟶ (discGroup J A).X) :
    a.displacement (g • p) h = g * a.displacement p h * g⁻¹ := by
  unfold displacement
  apply x.P.difference_eq
  rw [a.commute, mul_smul, inv_smul_smul, mul_smul, x.P.difference_smul]

theorem displacement_frame (t : W ⟶ Over.mk (puncture A).left) (h : W ⟶ (discGroup J A).X) :
    a.displacement (t ≫ x.frame) h = h ≫ ((baseChange (discSpec A).hom).map θ).hom.hom := by
  apply x.P.difference_eq
  rw [a.frame, GrpObj.inv_comp, inv_inv]

/-- Differentiate on the split first-order thickening of any disc test.
The torsor point is held constant along the infinitesimal direction. -/
def differential (p : W ⟶ x.P.X) (j : relativeKernel (discGroup J A) W) :
    relativeKernel (discGroup G A) W :=
  ⟨a.displacement (infinitesimalProj W ≫ p) j.val, by
    rw [displacement_comp, j.property, displacement_one]⟩

theorem differential_comp (f : U ⟶ W) (p : W ⟶ x.P.X) (j : relativeKernel (discGroup J A) W) :
    relativeKernelMap _ f (a.differential p j) =
      a.differential (f ≫ p) (relativeKernelMap _ f j) := by
  apply Subtype.ext
  change infinitesimalMap f ≫ a.displacement (infinitesimalProj W ≫ p) j.val = _
  rw [displacement_comp, infinitesimalMap_proj_assoc]
  rfl

theorem differential_smul (g : W ⟶ (discGroup G A).X) (p : W ⟶ x.P.X)
    (j : relativeKernel (discGroup J A) W) :
    (a.differential (g • p) j).val =
      (infinitesimalProj W ≫ g) * (a.differential p j).val * (infinitesimalProj W ≫ g)⁻¹ := by
  change a.displacement (infinitesimalProj W ≫ (g • p)) j.val = _
  rw [ModObj.comp_smul, displacement_smul]
  rfl

theorem differential_frame (j : relativeKernel (discGroup J A) (Over.mk (puncture A).left)) :
    (a.differential x.frame j).val = j.val ≫ ((baseChange (discSpec A).hom).map θ).hom.hom :=
  a.displacement_frame _ _

end Langlands.GroupScheme.Loop.Framed.IntegralAction
