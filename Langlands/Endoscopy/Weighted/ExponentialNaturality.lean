import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Rational.Characters

/-! # Naturality of the exponential graph and the large prime bound -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- A homomorphism carries the nilpotent set and series graph forward. In
particular the graph respects inner conjugation. Closed subgroups inherit the
rank and dimension bound from a group locally of finite type. -/
def ExponentialNaturalityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    (∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] (i : H ⟶ G),
      (∀ X, IsTopNilpotent H X → IsTopNilpotent G (Lie.targetMapLinear i F X)) ∧
      (∀ X g, IsLieExponential H X g →
        IsLieExponential G (Lie.targetMapLinear i F X) (rationalPoints.map i g)) ∧
      (LocallyOfFiniteType G.X.hom → IsClosedSubgroup i →
        WaldspurgerGroupBound F G → WaldspurgerGroupBound F H)) ∧
    (∀ (a : rationalPoints G) X,
      let Y := adjoint G F (AffineWeil.sectionsCoeffEquiv F G a) X
      (IsTopNilpotent G X → IsTopNilpotent G Y) ∧
      ∀ g, IsLieExponential G X g → IsLieExponential G Y (a * g * a⁻¹))

end Langlands.Endoscopy.Weighted
