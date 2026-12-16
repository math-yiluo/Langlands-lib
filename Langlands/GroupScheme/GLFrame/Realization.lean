import Langlands.GroupScheme.GLFrame.Basic
import Langlands.GroupScheme.FppfTorsor
import Langlands.GroupScheme.GeneralLinear

/-! # The frame functor to scheme torsors -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped MatrixGroups CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.GLFrame

variable {R S T : CommRingCat.{u}} {r : ℕ}

/-- The structure group over the given affine base. -/
abbrev group (R : CommRingCat.{u}) (r : ℕ) := GeneralLinear.groupScheme (Fin r) R

abbrev Torsor (R : CommRingCat.{u}) (r : ℕ) := FppfTorsor (group R r)

/-- Points of a torsor with the specified structure map. -/
abbrev Point (X : Torsor R r) (f : R ⟶ S) := Over.mk (Spec.map f) ⟶ X.X

/-- The underlying isomorphism of schemes over the base. -/
abbrev schemeIso {X Y : Torsor R r} (e : X ⟶ Y) : X.X ≅ Y.X :=
  FppfTorsor.Hom.iso e

/-- Entry coordinates of a group point over the specified algebra map. -/
def matrix (r : ℕ) (f : R ⟶ S) : (Over.mk (Spec.map f) ⟶ (group R r).X) ≃* GL (Fin r) S :=
  letI := f.hom.toAlgebra
  GeneralLinear.affinePointsEquiv (Fin r) R (CommAlgCat.of R S)

/-- Restrict a torsor point to a further affine test. -/
def restrictPoint {X : Torsor R r} {f : R ⟶ S} (g : S ⟶ T) (x : Point X f) :
    Point X (f ≫ g) :=
  (Over.homMk (Spec.map g) (Spec.map_comp f g).symm :
    Over.mk (Spec.map (f ≫ g)) ⟶ Over.mk (Spec.map f)) ≫ x

/-- A functor to actual left torsors, identified on affine tests with frames.
The identifications preserve changes of test, the group action and module isomorphisms. -/
structure Realization (r : ℕ) where
  functor : ∀ R : CommRingCat.{u}, Projective R r ⥤ Torsor R r
  point : ∀ {R S : CommRingCat.{u}} (P : Projective R r) (f : R ⟶ S),
    Point ((functor R).obj P) f ≃ Frame P f
  natural : ∀ {R S T : CommRingCat.{u}} (P : Projective R r) (f : R ⟶ S) (g : S ⟶ T)
    (x : Point ((functor R).obj P) f),
    point P (f ≫ g) (restrictPoint g x) = restrict g (point P f x)
  equivariant : ∀ {R S : CommRingCat.{u}} (P : Projective R r) (f : R ⟶ S)
    (a : Over.mk (Spec.map f) ⟶ (group R r).X) (x : Point ((functor R).obj P) f),
    point P f (a • x) = act (matrix r f a) (point P f x)
  map_point : ∀ {R S : CommRingCat.{u}} {P Q : Projective R r} (e : P ⟶ Q) (f : R ⟶ S)
    (x : Point ((functor R).obj P) f),
    point Q f (x ≫ (schemeIso ((functor R).map e)).hom) = mapFrame e (point P f x)

/-- The standard section over the base. -/
def Realization.standardPoint (F : Realization.{u} r) (R : CommRingCat.{u}) :
    Point ((F.functor R).obj (standard R r)) (𝟙 R) :=
  (F.point (standard R r) (𝟙 R)).symm (standardFrame (𝟙 R) r)

/-- The affine frame functors admit simultaneous scheme realizations. -/
def RealizationStatement : Prop := ∀ r : ℕ, Nonempty (Realization.{u} r)

end Langlands.GroupScheme.GLFrame
