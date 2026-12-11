# Bounded linear images of smooth families

`Langlands.Analysis.BoundedLinearImageSmoothFamilyStatement` states that a linear map into
smooth functions, bounded in the norm together with its derivatives, carries a smooth family of
vectors to a jointly smooth function.

## Statement

Let `M`, `V`, `W` and `F` be real normed spaces, `U ⊆ M` an open set and `n` a natural number.
Let `T : W →ₗ[ℝ] (M → F)` be a linear map with two properties:

- every `T f` is `C^n` on `U` (`ContDiffOn ℝ n (T f) U`);
- near every point `x₀ ∈ U` and for every order `j ≤ n` there is a constant `C` with
  `‖D^j (T f)(x)‖ ≤ C ‖f‖` for every `f ∈ W` and every `x` near `x₀`. Here `D^j` is
  `iteratedFDeriv ℝ j`.

Let `u : V → W` be a `C^n` map (`ContDiff ℝ n u`). The statement has two conclusions:

- the function `(x, a) ↦ T(u(a))(x)` is `C^n` on `U × V`;
- for `x ∈ U`, `k ≤ n`, `a ∈ V` and `w ∈ V^k`, the `k`-th derivative of `a ↦ T(u(a))(x)` at
  `a`, evaluated at `w`, is `T(D^k u(a)(w))(x)`.

The universes of `M`, `V`, `W` and `F` are independent.

## Origin and use

This is a standard fact of calculus in normed spaces, stated here without proof as an internal
analytic step. A proof: on a ball `B ⊆ U` around `x₀` where the bounds hold, `T` is a bounded
linear map from `W` to the Banach space `C^n_b(B, F)` of `C^n` functions on `B` whose derivatives
of order `≤ n` are bounded. The evaluation map `C^n_b(B, F) × B → F`, `(g, x) ↦ g(x)`, is `C^n`.
Its derivative at `(g, x)` is `(h, ξ) ↦ h(x) + Dg(x)ξ`, and the order-`(n−1)` case applies to
`Dg`. Composing the evaluation with the `C^n` map `a ↦ T(u(a))` gives the first conclusion. For
fixed `x`, `f ↦ T(f)(x)` is a continuous linear form by the bound with `j = 0`. Derivatives of a
`C^n` map commute with a continuous linear map, which gives the second conclusion.

The statement is the analytic step by which a continuous linear map on a Fréchet space of
functions, applied to a smooth family, gives a jointly smooth function. The proof of the
parametric regularity theorem `Langlands.RealReductive.ParametricCompactCartanInvariantIntegralStatement`
from its sources passes through it. There `W` is the Harish-Chandra Schwartz space `𝒞(⁰G)` of a
real reductive group. For each `n` it is normed by the sum of the weighted supremum of `|f|` and
the finitely many Schwartz seminorms that bound the derivatives of order `≤ n` of the invariant
integral `T f = F_f`. The map `T` is
`f ↦ F_f`, read in a chart of the regular set of a compact Cartan subgroup. The family `u` is
`a ↦ u_a`. Since `C^∞` means `C^n` for every `n`, the statement for each finite `n` gives joint
smoothness of `(x, a) ↦ F_{u_a}(x)`. Wallach 1988, 7.4.10, printed pp. 249–250, uses this step
when it applies Theorem 7.4.6 (printed p. 247) to the constant terms `u_Y`, which depend on the
split coordinate `Y`.

This module states the result and does not prove it.

Source: Wallach, *Real Reductive Groups I* (1988), Theorem 7.4.6, printed p. 247, and 7.4.10,
printed pp. 249–250 (source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`), for the use of the step.
