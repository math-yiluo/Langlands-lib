import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness

/-! # Rational points of an inner form conjugate to the image of a strongly regular point -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- Let `e` identify `J` with `G` over the algebraic closure, inner to the Galois action, let
`y` be a rational strongly regular elliptic representative of `J`, and let `x` be a rational
point of `G` conjugate over the algebraic closure to the image of `y` under `e`. Given one
`Choice` of `G`, the point `x` is the element of a strongly regular elliptic representative
`r` of `G`, and some isomorphism over the ground field from the torus of `y` to the torus of
`r` takes the point of `y` to the point of `r` and agrees, on points over the algebraic
closure, with the composite of `e` and conjugation by a point `g` of `G`. -/
def InnerCentralizerTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    (e : InnerIdentification J G), IsConnectedReductive J → IsConnectedReductive G →
    Nonempty (Choice F G) →
    ∀ (y : StrongRepresentative F J) (x : SectionPoints F G),
      IsConj (extendSection F G (AlgebraicClosure F) x)
        (e.ψ.toFun (𝟙 _) (extendSection F J (AlgebraicClosure F) y.element)) →
      ∃ r : StrongRepresentative F G, r.element = x ∧
        ∃ (i : y.a.torus ≅ r.a.torus) (g : Lie.AffinePoints G (AlgebraicClosure F)),
          rationalPoints.map (CommGroupScheme.groupHom i.hom) y.t = r.t ∧
          ∀ t : Lie.AffinePoints y.a.torus.toGrp (AlgebraicClosure F),
            GroupScheme.affinePointsTarget y.a.torus.toGrp
              (CommGroupScheme.groupHom i.hom ≫ r.a.inclusion)
              (CommAlgCat.of F (AlgebraicClosure F)) t =
            g * e.ψ.toFun (𝟙 _) (GroupScheme.affinePointsTarget y.a.torus.toGrp
              y.a.inclusion (CommAlgCat.of F (AlgebraicClosure F)) t) * g⁻¹

end Langlands.Stabilization.Elliptic
