import Langlands.Stabilization.Singular.InnerFundamental
import Langlands.Stabilization.Singular.CentralizerTwist
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery

/-! # Recovering inner twists and conjugate squares over the algebraic closure -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.Opposite GroupScheme Elliptic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The local isomorphism of an inner identification yields a geometric inner twist.
A conjugation formula for its restriction gives conjugate composites after base change. -/
def GeometricTwistStatement : Prop :=
  ∀ (F : Type) [Field F] (J G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive J → IsConnectedReductive G → ∀ (e : InnerIdentification J G),
    IsInnerGeometric (AlgebraicClosure F) e.ψ.toBaseChangeIso ∧
    ∀ (P I : GroupScheme (Spec (CommRingCat.of F))) (j : P ⟶ J) (i : I ⟶ G)
      (r : InnerIdentification P I) (g : Lie.AffinePoints G (AlgebraicClosure F)),
      (∀ (V : Over (Spec (CommRingCat.of F)))
        (a : V ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (AlgebraicClosure F))))
        (z : V ⟶ P.X),
        r.ψ.toFun a z ≫ i.hom.hom = (a ≫ g) * e.ψ.toFun a (z ≫ j.hom.hom) * (a ≫ g)⁻¹) →
      HomConjugate
        ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map j ≫
          e.ψ.toBaseChangeIso.hom)
        (r.ψ.toBaseChangeIso.hom ≫
          (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map i)

end Langlands.Stabilization.Singular
