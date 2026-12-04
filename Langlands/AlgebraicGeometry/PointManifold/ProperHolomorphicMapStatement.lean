import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Holomorphic maps between complex points of smooth proper schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- GAGA for morphisms of smooth proper complex schemes: every holomorphic map between their
complex points, for the analytic atlases `smoothSchemePointCharts`, is induced by a morphism
of schemes over `Spec ℂ`. -/
def ProperHolomorphicMapAlgebraicityStatement : Prop :=
  ∀ (X Y : Over (Spec (CommRingCat.of ℂ))) (n m : ℕ)
    (hX : SmoothOfRelativeDimension n X.hom) (hY : SmoothOfRelativeDimension m Y.hom),
    IsProper X.hom → IsProper Y.hom →
    ∀ f : RationalPoint ℂ X → RationalPoint ℂ Y,
      (letI := smoothSchemePointCharts hX
       letI := smoothSchemePointCharts hY
       ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f) →
      ∃ g : X ⟶ Y, ∀ p : RationalPoint ℂ X, p ≫ g = f p

end Langlands.AlgebraicGeometry.PointManifold
