import Langlands.Ngo.Hitchin.BunStack
import Langlands.AlgebraicGeometry.Stacks.AlgebraicStack
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # The scheme diagonal of the bundle stack of a curve -/

universe u
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- Isomorphisms between two bundles on a proper smooth curve in families are
represented on all test schemes by a scheme locally of finite presentation. -/
def BunSchemeDiagonalStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    (G : GroupScheme X.left) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (T : Over (Spec (.of k))) (x y : (bunStack X G).obj (.mk (op T))),
    ∃ I : Over T.left, Nonempty ((AlgebraicSpace.schemeYoneda T.left).obj I ≅
      Stacks.diagonalFiber (bunStack X G) x y) ∧ LocallyOfFinitePresentation I.hom

end Langlands.Ngo.Hitchin
