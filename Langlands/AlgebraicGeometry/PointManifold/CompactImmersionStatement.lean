import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints

/-! # Compact immersed complex manifolds in smooth complex schemes are Zariski closed -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- Chow's theorem for compact immersed submanifolds: let `T` be a smooth, separated,
quasi-compact scheme over `Spec ℂ`, and let `s` be an injective holomorphic immersion of a
compact complex manifold `M` into the complex points of `T`, for the analytic atlas
`smoothSchemePointCharts`. Then the image of `s` is the set of complex points of a
Zariski-closed subset of `T`. -/
def CompactImmersionZariskiClosedStatement : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of ℂ))) (N : ℕ) (hT : SmoothOfRelativeDimension N T.hom),
    IsSeparated T.hom → QuasiCompact T.hom →
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M] [CompactSpace M] (s : M → RationalPoint ℂ T),
      (letI := smoothSchemePointCharts hT
       ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s) →
      Function.Injective s →
      (letI := smoothSchemePointCharts hT
       ∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x)) →
      ∃ C : Set T.left, IsClosed C ∧
        ∀ q : RationalPoint ℂ T, q.left (IsLocalRing.closedPoint ℂ) ∈ C ↔ q ∈ Set.range s

end Langlands.AlgebraicGeometry.PointManifold
