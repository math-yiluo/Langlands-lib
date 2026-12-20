import Langlands.Endoscopy.EllipticSL2.Scheme
import Langlands.GroupScheme.PointCentralizer

/-! # The quadratic norm-one torus and its regular sections in SL₂ -/

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.EllipticSL2

/-- Over a characteristic-zero field with nonsquare `d`, the norm-one matrix embedding
is a closed anisotropic maximal torus. Its range is the entire subgroup functor
centralizing any rational image with nonzero second coordinate. -/
def SchemeStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)],
    IsClosedSubgroup (schemeEmbed d) ∧
    IsAnisotropic (schemeTorus d).toGrp ∧
    IsMaximalTorus (T := schemeTorus d) (schemeEmbed d) ∧
    ∀ z : Torus d, z.val.val.im ≠ 0 →
      SubgroupFunctor.range (schemeEmbed d) =
        pointCentralizer (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)) (rationalSection d z)

end Langlands.Endoscopy.EllipticSL2
