import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Bounded linear images of smooth families

A linear map `T` from a normed space `W` to functions on an open set `U`, whose images are `C^n`
on `U` with derivatives of order `≤ n` bounded locally uniformly by `C ‖f‖`, carries a `C^n`
family `a ↦ u_a` in `W` to a function `(x, a) ↦ T(u_a)(x)` that is jointly `C^n`, with
derivatives in `a` given by `T` applied to the derivatives of `u`.
-/

set_option autoImplicit false

namespace Langlands.Analysis

open scoped ContDiff _root_.Topology

universe u v w z

/-- **Bounded linear images of smooth families are jointly smooth.** Let `M`, `V`, `W`, `F` be
real normed spaces, `U ⊆ M` open, `n ∈ ℕ`, and `T : W → (M → F)` a linear map such that

* every `T f` is `C^n` on `U`;
* near every `x₀ ∈ U` the derivatives of order `j ≤ n` are bounded by the norm:
  `‖D^j (T f)(x)‖ ≤ C ‖f‖` for all `f` and all `x` near `x₀`, with `C` depending on `x₀` and `j`.

Then for every `C^n` map `u : V → W` the function `(x, a) ↦ T(u(a))(x)` is `C^n` on `U × V`, and
for `x ∈ U`, `k ≤ n` the `k`-th derivative of `a ↦ T(u(a))(x)` at `a`, evaluated at
`w ∈ V^k`, is `T(D^k u(a)(w))(x)`. -/
def BoundedLinearImageSmoothFamilyStatement : Prop :=
  ∀ (M : Type u) [NormedAddCommGroup M] [NormedSpace ℝ M]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Type w) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Type z) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (U : Set M), IsOpen U →
    ∀ T : W →ₗ[ℝ] M → F,
      (∀ f : W, ContDiffOn ℝ n (T f) U) →
      (∀ x₀ ∈ U, ∀ j ≤ n, ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ f : W,
        ‖iteratedFDeriv ℝ j (T f) x‖ ≤ C * ‖f‖) →
      ∀ u : V → W, ContDiff ℝ n u →
        ContDiffOn ℝ n (fun p : M × V => T (u p.2) p.1) (U ×ˢ Set.univ) ∧
          ∀ x ∈ U, ∀ k ≤ n, ∀ (a : V) (w : Fin k → V),
            iteratedFDeriv ℝ k (fun a' => T (u a') x) a w = T (iteratedFDeriv ℝ k u a w) x

end Langlands.Analysis
