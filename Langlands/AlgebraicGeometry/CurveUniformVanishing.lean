import Langlands.AlgebraicGeometry.LocallyFreeRank
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Uniform vanishing of `H¹` for twists of a vector bundle on a curve

For a locally free module `F` of finite rank on a smooth proper geometrically connected curve
`X` over a field `k`, the first cohomology of `F_K ⊗ L` vanishes for every field extension
`K/k` and every line bundle `L` on `X_K` of degree at least a bound `d₀` that depends only on
`F`. This is the vanishing behind the large-degree interpolation in the proof of
Proposition 5.7.2 of Ngô, *Le lemme fondamental pour les algèbres de Lie* (printed p. 103),
where the line bundles are `D^{⊗ e}(-Σ N_i x_i)` on the curve over an algebraically closed
extension.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.CurveUniformVanishing

/-- Let `X` be a smooth proper geometrically connected curve over a field `k` and `F` a
locally free `𝒪_X`-module of rank `r`. There is `d₀ : ℤ` such that for every field extension
`K/k` and every invertible module `L` on `X_K = X ×_k K` with `deg L ≥ d₀`, the first
cohomology `H¹(X_K, F_K ⊗ L)` vanishes, where `F_K` is the pullback of `F` along the
projection `X_K ⟶ X` and `deg L` is computed over `K`. -/
def UniformVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))] (F : X.Modules) (r : ℕ),
    Langlands.Scheme.Modules.IsLocallyFreeOfRank F r →
    ∃ d₀ : ℤ, ∀ (K : Type u) [Field K] [Algebra k K]
      (L : (pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))).Modules),
      L.IsInvertible → d₀ ≤ L.degree K →
        Subsingleton
          (((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of k))
            (Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj F ⊗ L).H 1)

end Langlands.AlgebraicGeometry.CurveUniformVanishing
