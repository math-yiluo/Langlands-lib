import Langlands.AlgebraicGeometry.EtaleFamilyComponents
import Langlands.Ngo.Hitchin.RigidifiedComponents
import Langlands.Ngo.Hitchin.PicardProduct

/-!
# Component assignments of Picard torsors

Geometric values of unframed families on the small étale site of the
parameter space, with the criterion for openness of component equality.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A)

/-- Affineness only on curves over geometric parameters. -/
def GeometricCentralizersAffine : Prop :=
  ∀ p : Geometric A.left, IsAffineHom (testCentralizer X J a (Over.mk p.s)).X.hom

variable [Smooth J.X.hom] (h : GeometricCentralizersAffine X J a)

/-- Geometric component group with the contracted product law. -/
abbrev geometricPicardGroup (p : Geometric A.left) : AddCommGrpCat.{u+1} := by
  letI := h p
  letI := centralizer_smooth X J (testParameter X a (Over.mk p.s))
  exact AddCommGrpCat.of (picardComponents (testCurve X A (Over.mk p.s))
    (testCentralizer X J a (Over.mk p.s)))

/-- The family of unframed torsors on a test scheme. -/
abbrev picardTest (T : Over A.left) :=
  FppfTorsor.Fiber J.toGrp ((parameterTests X a).obj T)

/-- Take the class of the pullback torsor for each lift of each geometric point. -/
def picardValues (U : A.left.Etale) (P : picardTest X J a ((Scheme.Etale.forget A.left).obj U)) :
    Values (geometricPicardGroup X J a h) U :=
  fun p t => picardClass (testCurve X A (Over.mk p.s)) (testCentralizer X J a (Over.mk p.s))
    ((FppfTorsor.reindex J.toGrp ((parameterTests X a).map t)).obj P)

/-- The assignments induced by a single unframed torsor over the test curve. -/
def picardFamilies (U : A.left.Etale) : Set (Values (geometricPicardGroup X J a h) U) :=
  Set.range (picardValues X J a h U)

/-- Component assignments persist under restriction, and equality of two
families on geometric components is an open condition. -/
def PicardFamilyComponentsStatement : Prop :=
  ∀ (B : Scheme.{u}) (X : Over B) (A : Over B) (C : Over X.left)
    (J : CommGroupScheme C.left) [Smooth J.X.hom] (a : Parameter X C A)
    (h : GeometricCentralizersAffine X J a) (x : A ⟶ X)
    [GeometricallyConnected (markedGroup X J a x).X.hom],
    Nonempty (RigidifiedRepresentation X J a x) →
    Stable (picardFamilies X J a h) ∧ OpenEquality (picardFamilies X J a h)

end Langlands.Ngo.Hitchin
