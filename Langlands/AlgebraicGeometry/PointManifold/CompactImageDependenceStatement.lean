import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeLocalValues

/-! # Algebraic dependence of regular functions along a compact complex manifold -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- Siegel's bound along a compact complex manifold: let `T` be a smooth, separated,
quasi-compact scheme over `Spec ℂ`, let `M` be a compact Hausdorff complex manifold of
dimension `n` and let `s` be a holomorphic map from `M` to the complex points of `T`, for
the analytic atlas `smoothSchemePointCharts`. Then any `n + 1` regular functions on an
affine open `W` of `T` satisfy a nonzero polynomial relation over `ℂ` at every point of `M`
that `s` maps into `W`. -/
def CompactImageAlgebraicDependenceStatement : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of ℂ))) (N : ℕ) (hT : SmoothOfRelativeDimension N T.hom),
    IsSeparated T.hom → QuasiCompact T.hom →
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin n → ℂ) M]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M] [CompactSpace M] (s : M → RationalPoint ℂ T),
      (letI := smoothSchemePointCharts hT
       ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s) →
      ∀ (W : T.left.Opens), IsAffineOpen W → ∀ b : Fin (n + 1) → Γ(T.left, W),
        ∃ P : MvPolynomial (Fin (n + 1)) ℂ, P ≠ 0 ∧
          ∀ (x : M) (hx : (s x).left (IsLocalRing.closedPoint ℂ) ∈ W),
            MvPolynomial.eval
              (fun i => Picard.pointEval T (s x) (T.left.presheaf.germ W _ hx (b i))) P = 0

end Langlands.AlgebraicGeometry.PointManifold
