import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Smoothness of the reduced subscheme on a Zariski-closed compact submanifold -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- Smoothness of the reduced subscheme on a Zariski-closed compact submanifold: let `T` be a
smooth separated scheme over `Spec ℂ` and let `s` be an injective holomorphic immersion of a
compact complex manifold `M` of dimension `d` into the complex points of `T`, for the analytic
atlas `smoothSchemePointCharts`. If `C` is a closed subset of `T` whose complex points are
exactly the points of the image of `s`, then the reduced closed subscheme on `C`, with the
composite structure morphism to `Spec ℂ`, is smooth of relative dimension `d`. -/
def ReducedSubmanifoldSmoothStatement : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of ℂ))) (N : ℕ) (hT : SmoothOfRelativeDimension N T.hom),
    IsSeparated T.hom →
    ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
      [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M] (s : M → RationalPoint ℂ T),
      (letI := smoothSchemePointCharts hT
       ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s) →
      Function.Injective s →
      (letI := smoothSchemePointCharts hT
       ∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) s x)) →
      ∀ C : TopologicalSpace.Closeds T.left,
        (∀ q : RationalPoint ℂ T, q.left (IsLocalRing.closedPoint ℂ) ∈ C ↔ q ∈ Set.range s) →
        SmoothOfRelativeDimension d
          ((Scheme.IdealSheafData.vanishingIdeal C).subschemeι ≫ T.hom)

end Langlands.AlgebraicGeometry.PointManifold
