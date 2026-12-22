import Langlands.Stabilization.Descent.TamagawaCohomology
import Langlands.Stabilization.TwistedElliptic.EllipticIndex

/-! # Adelic-class triangle for the cohomological index -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open TwistedElliptic Adelic

universe u

namespace Tamagawa

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- Adelic classes of `Tsc → V` in degrees `-2,-1`. -/
def coverPair : CoeffComplex (Gal F) where
  A := Classes R.Tsc
  B := Classes R.V
  C := PUnit.{u+1}
  α := classAction R.Tsc
  β := classAction R.V
  «γ» := 1
  f := (classMap R.v).comp (classMap R.r)
  g := 1
  naturalF σ x := by
    simp only [MonoidHom.comp_apply, classMap_action]
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

/-- Adelic classes of `T → V` in degrees `-2,-1`. -/
def torusPair : CoeffComplex (Gal F) where
  A := Classes R.T
  B := Classes R.V
  C := PUnit.{u+1}
  α := classAction R.T
  β := classAction R.V
  «γ» := 1
  f := classMap R.v
  g := 1
  naturalF := classMap_action R.v
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

/-- The morphism `(1,v)` out of the shifted ambient complex. -/
def toCover : R.shiftedAmbient.Map (coverPair R) where
  a := MonoidHom.id _
  b := classMap R.v
  c := 1
  actA _ _ := rfl
  actB := classMap_action R.v
  actC _ _ := rfl
  squareF _ := rfl
  squareG _ := rfl

/-- The morphism `(r,1)` on the two cones. -/
def toTorus : (coverPair R).Map (torusPair R) where
  a := classMap R.r
  b := MonoidHom.id _
  c := 1
  actA := classMap_action R.r
  actB _ _ := rfl
  actC _ _ := rfl
  squareF _ := rfl
  squareG _ := rfl

end Tamagawa

open Tamagawa

/-- The two exactness assertions of VII.7.14 and the induced identification
of the degree-one cokernel with the last kernel. -/
def TamagawaTriangleStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} (R : TorusResolution i),
    VanishesTwo R.shiftedStable.classes → R.shiftedAmbient.DiscreteAction →
    R.shiftedInclusion.onH0.range = (toCover R).onH0.ker ∧
    (toCover R).onH0.range = (toTorus R).onH0.ker ∧
    ∃ e : R.DegreeOneCokernel ≃* (toTorus R).onH0.ker,
      ∀ x : R.AmbientClassH1, (e (QuotientGroup.mk' R.shiftedInclusion.onH0.range x)).val =
        (toCover R).onH0 x

end Langlands.Stabilization.Descent
