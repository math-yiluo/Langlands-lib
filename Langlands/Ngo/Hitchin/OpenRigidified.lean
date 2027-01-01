import Langlands.Ngo.Hitchin.KostantPointedEvaluation

/-! # Rigidification for open subgroups of a smooth affine group -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
universe u

namespace Langlands.Ngo.Hitchin

/-- If evaluation at the mark is injective on every test for a smooth
commutative affine group, each open subgroup has fppf descent of framed
classes and the smooth scheme criterion for rigidified presentations. -/
def OpenRigidifiedStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
    (J : CommGroupScheme C.left) [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (J' : CommGroupScheme C.left) (i : J' ⟶ J)
    [IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left]
    (a : Parameter X C A) (x : A ⟶ X),
    (∀ T : Over A.left, Function.Injective (markedEvaluation X J a x T)) →
      HasMarkedRigidity X J' a x

end Langlands.Ngo.Hitchin
