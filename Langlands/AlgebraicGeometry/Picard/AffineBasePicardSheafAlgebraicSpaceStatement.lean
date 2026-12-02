import Langlands.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import WeilConjectures.AlgebraicGeometry.Picard.Defs

/-! # The Picard algebraic space over an affine base -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

open AlgebraicSpace

/-- The fppf Picard sheaf of a proper flat morphism of finite presentation to an
affine base with geometrically reduced and geometrically connected fibres is an
algebraic space with a locally finite type étale surjective scheme atlas. -/
def AffineBasePicardSheafAlgebraicSpaceStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (X : Scheme.{u}) (f : X ⟶ Spec (.of R)),
    IsProper f → Flat f → LocallyOfFinitePresentation f →
    GeometricallyReduced f → GeometricallyConnected f →
      IsAlgebraicSpace _ (picardFunctor f) ∧
      ∃ (U : Over (Spec (.of R))) (a : (schemeYoneda _).obj U ⟶ (picardFunctor f).obj),
        IsEtale a ∧ IsSurjective a ∧ LocallyOfFiniteType U.hom

end Langlands.AlgebraicGeometry.Picard
