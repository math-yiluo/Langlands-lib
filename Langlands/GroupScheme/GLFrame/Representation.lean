import Langlands.GroupScheme.GLFrame.Cocycle
import Mathlib.RingTheory.RingHom.FinitePresentation

/-! # Affine representation of the frame functor -/

universe u
open CategoryTheory

namespace Langlands.GroupScheme.GLFrame

/-- A coordinate algebra with a natural bijection between its points and frames. -/
structure Coordinates {R : CommRingCat.{u}} {r : ℕ} (P : Projective R r) where
  A : CommAlgCat.{u} R
  flat : (test A).hom.FaithfullyFlat
  fp : (test A).hom.FinitePresentation
  point : ∀ S : CommAlgCat.{u} R, (A ⟶ S) ≃ Frame P (test S)
  natural : ∀ {S T : CommAlgCat.{u} R} (g : S ⟶ T) (x : A ⟶ S),
    point T (x ≫ g) = restrictAlg g (point S x)

/-- Frames of a constant rank finite projective are represented by an affine fppf scheme. -/
def RepresentationStatement : Prop :=
  ∀ (R : CommRingCat.{u}) (r : ℕ) (P : Projective R r), Nonempty (Coordinates P)

end Langlands.GroupScheme.GLFrame
