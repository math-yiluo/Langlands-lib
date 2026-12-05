import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints
import Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Chow's theorem for compact complex submanifolds of projective space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- Chow's theorem for compact complex submanifolds of projective space. Let `M` be a compact
complex analytic manifold of dimension `d` and `φ` an injective holomorphic immersion of `M`
into the complex points of projective `N`-space, for the analytic atlas
`smoothSchemePointCharts`. Then there are a scheme `X` over `Spec ℂ`, smooth of relative
dimension `d` and proper, a closed immersion `i` of `X` into projective `N`-space over `Spec ℂ`,
and an analytic diffeomorphism `ψ` from `M` onto the complex points of `X` with
`ψ x ≫ i = φ x` for every `x`. -/
def ProjectiveSubmanifoldAlgebraicityStatement : Prop :=
  ∀ (N d : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (φ : M → RationalPoint ℂ (Over.mk (projectiveSpaceToSpec ℂ N))),
    (letI := smoothSchemePointCharts (X := Over.mk (projectiveSpaceToSpec ℂ N))
        (ProjectiveSpace.smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
     ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω φ) →
    Function.Injective φ →
    (letI := smoothSchemePointCharts (X := Over.mk (projectiveSpaceToSpec ℂ N))
        (ProjectiveSpace.smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
     ∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) φ x)) →
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (hX : SmoothOfRelativeDimension d X.hom)
      (i : X ⟶ Over.mk (projectiveSpaceToSpec ℂ N)),
      IsProper X.hom ∧ IsClosedImmersion i.left ∧
      ∃ ψ : (letI := smoothSchemePointCharts hX
          Diffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) M (RationalPoint ℂ X) ω),
        ∀ x : M, ψ x ≫ i = φ x

end Langlands.AlgebraicGeometry.PointManifold
