import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPoints
import Langlands.GroupScheme.GeometricComponents

/-! # Components of a locally finite type commutative group scheme -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPoint

open GaloisPointComparison IdentityComponent

universe u

/-- The actual connected component of a geometric point, after viewing the
point as a section of the base change to the algebraic closure. -/
noncomputable def geometricPointComponent (k : Type u) [Field k]
    (G : CommGroupScheme (Spec (CommRingCat.of k))) (x : geometricPoints k G) :
    GeometricComponents k G.toGrp :=
  pointComponent (baseChanged k (AlgebraicClosure k) G.toGrp)
    ((baseChangeCoeffEquiv k (AlgebraicClosure k) G.toGrp).symm x)

/-- The quotient by the neutral points realizes the set of geometric
components with its coefficient action. The quotient is finite for a
quasi-compact group. -/
def PointComponentsStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom],
    let c := componentProjection k G
    Function.Surjective c ∧
    (QuasiCompact G.X.hom → Finite (componentGroup k G)) ∧
    ∃ (e : componentGroup k G ≃ GeometricComponents k G.toGrp)
      (ρ : Gal(AlgebraicClosure k/k) →* MulAut (componentGroup k G)),
      (∀ x, e (c x) = geometricPointComponent k G x) ∧
      (∀ g x, c (g • x) = ρ g (c x)) ∧
      ∀ g a, e (ρ g a) = coefficientComponents k (AlgebraicClosure k) G.toGrp g (e a)

end Langlands.GroupScheme.GaloisPoint
