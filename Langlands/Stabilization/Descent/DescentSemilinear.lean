import Langlands.Stabilization.Descent.DescentPinned
import Langlands.GroupScheme.Rational.ConjugateSection

/-! # Algebraic transport on the connected centralizer and its maximal torus -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent
open GroupScheme TwistedElliptic DescentBased DescentPinned

namespace DescentSemilinear

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
  [IsAffineHom H.X.hom]

/-- The point model is induced by a closed subgroup of the ambient group. -/
def Algebraic (e : rationalPoints H ≃* L.connectedPoints q) : Prop :=
  ∃ j : H ⟶ overClosure L.group, IsClosedSubgroup j ∧
    ∀ y, geomEquiv L.group (rationalPoints.map j y) = (e y).val

/-- The group isomorphism after Galois base change realizes the prescribed
transport and restricts to the indicated torus isomorphism. -/
def Transport (P : SplitPinning H) (e : rationalPoints H ≃* L.connectedPoints q)
    (σ : Gal F) (n : Geom L.group) : Prop :=
  let b := galoisBaseMap F (AlgebraicClosure F) σ
  ∃ (f : (GroupScheme.baseChange b).obj H ≅ H)
    (t : (CommGroupScheme.baseChange b).obj P.torus ≅ P.torus),
    (GroupScheme.baseChange b).map P.inclusion ≫ f.hom =
      CommGroupScheme.groupHom t.hom ≫ P.inclusion ∧
    ∀ y, (e (rationalPoints.map f.hom (baseChangeSectionHom b H y))).val =
      move σ n (e y).val

end DescentSemilinear

/-- Semilinear realization of each based lift before normalization of marks. -/
def DescentSemilinearStatement : Prop :=
  DescentBasedStatement →
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L}
    (p : MW.Parameter A D) (q : Geom L.group), A.T.Represents q p.val.mu →
    ∀ {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} [IsAffineHom H.X.hom]
      (P : SplitPinning H) (e : rationalPoints H ≃* L.connectedPoints q),
      DescentSemilinear.Algebraic e → Torus A P e →
      ∀ σ n, Lift p q σ n → DescentSemilinear.Transport P e σ n

end Langlands.Stabilization.Descent
