import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Compact submanifolds cut out by smooth closed subschemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- A compact submanifold cut out by a smooth closed subscheme is its complex manifold: let `T`
be a smooth separated scheme over `Spec ℂ`, let `X` be a scheme over `Spec ℂ` that is smooth of
relative dimension `d`, and let `i : X ⟶ T` be a closed immersion over `Spec ℂ`. Let `s` be an
injective holomorphic immersion of a compact complex manifold `M` of dimension `d` into the
complex points of `T`, for the analytic atlases `smoothSchemePointCharts`, whose image consists
of exactly the complex points of `T` that factor through `i`. Then there is an analytic
diffeomorphism `ψ` from `M` onto the complex points of `X` with `ψ x ≫ i = s x` for every
`x`. -/
def ClosedImmersionSubmanifoldDiffeomorphStatement : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of ℂ))) (N : ℕ) (hT : SmoothOfRelativeDimension N T.hom),
    IsSeparated T.hom →
    ∀ (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) (hX : SmoothOfRelativeDimension d X.hom)
      (i : X ⟶ T), IsClosedImmersion i.left →
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
      [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M] (s : M → RationalPoint ℂ T),
      (letI := smoothSchemePointCharts hT
       ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s) →
      Function.Injective s →
      (letI := smoothSchemePointCharts hT
       ∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) s x)) →
      (∀ q : RationalPoint ℂ T, q ∈ Set.range s ↔ ∃ p : RationalPoint ℂ X, p ≫ i = q) →
      ∃ ψ : (letI := smoothSchemePointCharts hX
          Diffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) M (RationalPoint ℂ X) ω),
        ∀ x : M, ψ x ≫ i = s x

end Langlands.AlgebraicGeometry.PointManifold
