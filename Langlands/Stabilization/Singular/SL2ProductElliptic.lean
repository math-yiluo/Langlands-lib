import Langlands.Endoscopy.EllipticSL2.Scheme
import Langlands.GroupScheme.Products
import Langlands.GroupScheme.Rational.Characters

/-! # Central cocharacters of a singular elliptic centralizer -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Endoscopy.EllipticSL2
open CategoryTheory.MonoidalCategory

set_option autoImplicit false

/-- The representing product of the norm-one torus with SL₂ has no nontrivial
central cocharacters over the base field. -/
def SL2ProductEllipticStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]
    (μ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ (schemeTorus d).toGrp ⊗
      SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)), IsCentral μ → μ = 0

end Langlands.Stabilization.Singular
