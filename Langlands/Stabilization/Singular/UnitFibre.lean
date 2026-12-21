import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.GroupScheme.Products

/-! # Conjugacy classes in the fibre of a point with an identity coordinate -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Global Elliptic
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Taking a product with the identity preserves the entire diagram of classes in
one geometric fibre, with no restriction on the centralizer of the first point. -/
def UnitFibreStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G H : GroupScheme (Spec (CommRingCat.of F))) (x : SectionPoints F G),
    let y := (productPointsEquiv G H (𝟙_ _)).symm (x, 1)
    let z := ConjClasses.mk (extendSection F G (AlgebraicClosure F) x)
    let w := ConjClasses.mk (extendSection F (G ⊗ H) (AlgebraicClosure F) y)
    ∃ (r : RationalClasses F G z ≃ RationalClasses F (G ⊗ H) w)
      (a : AdelicClasses F G z ≃ AdelicClasses F (G ⊗ H) w),
      (∀ c (v : SectionPoints F (G ⊗ H)),
        ConjClasses.mk v = (r c).val ↔
          ConjClasses.mk (productPointsEquiv G H _ v).1 = c.val ∧
          (productPointsEquiv G H _ v).2 = 1) ∧
      (∀ c (v : AdelicGroupPoints F (G ⊗ H)),
        ConjClasses.mk v = (a c).val ↔
          ConjClasses.mk (productPointsEquiv G H _ v).1 = c.val ∧
          (productPointsEquiv G H _ v).2 = 1) ∧
      ∀ c, localize F (G ⊗ H) w (r c) = a (localize F G z c)

end Langlands.Stabilization.Singular
