import Langlands.Stabilization.Elliptic.RationalTransferSteps

/-! # Rational points of Galois-stable strongly regular classes over the algebraic closure

Steinberg's theorem for simply connected quasi-split groups, stated for strongly regular points
over the algebraic closure. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- Steinberg (1965), Theorem 1.7, for strongly regular points over the algebraic closure: let `D` be a simply connected quasi-split group over a
field `F` of characteristic zero, `c : C ⟶ D` a closed torus over `F`, and `y` a point of `D`
over the algebraic closure whose all-test centralizer in the base change of `D` lies in the
base change of `C`. If the geometric conjugacy class of `y` is Galois-stable, it contains a
rational point. -/
def SimplyConnectedClassRationalStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {D : GroupScheme (Spec (CommRingCat.of F))},
    IsSimplyConnected D → IsQuasiSplit D →
    ∀ (C : GroupScheme (Spec (CommRingCat.of F))) (c : C ⟶ D), IsTorus C →
      IsClosedSubgroup c →
    ∀ (y : rationalPoints
        ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj D)),
      (∀ {Z : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
          (x : Z ⟶ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj D).X),
        x * (toUnit Z ≫ y) = (toUnit Z ≫ y) * x →
          ∃ s : Z ⟶ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj C).X,
            s ≫ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map c).hom.hom =
              x) →
      IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) D y) →
      ∃ (γ₀ : SectionPoints F D)
        (g : rationalPoints
          ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj D)),
        g * y * g⁻¹ = baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) D γ₀

end Langlands.Stabilization.Elliptic
