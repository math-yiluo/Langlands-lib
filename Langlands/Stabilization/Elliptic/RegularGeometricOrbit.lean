import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness

/-! # The reduced closed subscheme of a strongly regular geometric class -/

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- The class of the image of a strongly regular elliptic representative is
realized on geometric points by a reduced closed subscheme over the base field. -/
def RegularGeometricOrbitStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (e : InnerIdentification J G),
    IsConnectedReductive J → IsConnectedReductive G → ∀ z : StrongClass F J,
    ∃ (O : Over (Spec (CommRingCat.of F))) (i : O ⟶ G.X), IsClosedImmersion i.left ∧
      IsReduced O.left ∧ ∀ x : Lie.AffinePoints G (AlgebraicClosure F),
        (∃ p : (algSpec (CommRingCat.of F)).obj
          (op (CommAlgCat.of F (AlgebraicClosure F))) ⟶ O, p ≫ i = x) ↔ IsConj (e.point z) x

end Langlands.Stabilization.Elliptic
