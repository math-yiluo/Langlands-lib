import Langlands.Ngo.Hitchin.RigidifiedRepresentation

/-! # Restriction of a rigidified Picard presentation to a new parameter scheme -/

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

/-- Upon pulling a parameter and its marking back along an arbitrary
test, the base change of the presenting group represents the new
rigidified Picard functor with its contracted product law. -/
def RigidifiedParameterChangeStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
    (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)
    (E : RigidifiedRepresentation X J a x) (T : Over A.left),
    ∃ E' : RigidifiedRepresentation X J (testParameter X a T) (testProjection A T ≫ x),
      E'.group = (CommGroupScheme.baseChange T.hom).obj E.group

end Langlands.Ngo.Hitchin
