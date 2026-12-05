# Theta functions of `3 H` separate tangent vectors

Module `Langlands.AbelianScheme.ThetaFunctions.Immersion`, namespace `Langlands.AbelianScheme`
(the general lemma) and `Langlands.AbelianScheme.ThetaForm` (the rest).

`Λ` is a `ℤ`-submodule of `Fin d → ℂ` and `H : ThetaForm Λ` (module
`Langlands.AbelianScheme.ThetaFunctions.Basic`); the last two results assume
`DiscreteTopology Λ` and `IsZLattice ℝ Λ`. The general lemma is about holomorphic functions on
a finite-dimensional complex normed space `E`. `D` denotes `fderiv ℂ`.

## Results

- `exists_eq_linear_add_mul_of_sum_eq`: let `f, g : E → ℂ` be holomorphic with `f` not
  identically zero, and suppose that, with `w = s - x - y` for a fixed `s`,
  `g x f y f w + f x g y f w + f x f y g w = c f x f y f w` for all `x, y`. Then there are
  `κ ∈ ℂ` and a continuous complex linear form `ℓ` with `g x = (ℓ x + κ) f x` for all `x`.
- `hasFDerivAt_factor`: the derivative of `z ↦ H.factor u z` at `x` is
  `H.factor u x • π H(·, u)`.
- `eq_of_fderiv_eq`: if a nonzero theta function `θ` of `H` satisfies
  `Dθ(x) v = (ℓ x + κ) θ x` for all `x`, with `ℓ` complex linear, then `ℓ u = π H(v, u)` for
  every `u ∈ Λ`.
- `eq_zero_of_forall_mem_eq`: if a continuous complex linear form `ℓ` satisfies
  `ℓ u = π H(v, u)` for all `u ∈ Λ`, then `v = 0`.
- `eq_zero_of_forall_fderiv_eq_mul` (**separation of tangent vectors**): if every theta
  function `φ` of `3 H` satisfies `Dφ(z₀) v = c φ(z₀)` (for fixed `z₀`, `v` and `c`), then
  `v = 0`.

## Proofs

- `exists_eq_linear_add_mul_of_sum_eq`. Write `M_u(x) = f x Dg(x) u - g x Df(x) u`. Replacing
  `(x, y)` by `(x + t u, y - t u)` keeps `w` fixed; differentiating the identity in `t` at `0` and
  eliminating `c` with the identity itself gives
  `f w (f y² M_u(x) - f x² M_u(y)) = 0`. As in the module
  `Langlands.AbelianScheme.ThetaFunctions.Separation`, `eq_zero_of_mul_eq_zero` removes the
  factor `f (s - x - y)`, so `f y² M_u(x) = f x² M_u(y)` for all `x, y, u`. For `y₀` with
  `f y₀ ≠ 0` put `ℓ = (f y₀)⁻² (f y₀ Dg(y₀) - g y₀ Df(y₀))`; then `M_u = ℓ(u) f²`. This says
  that `G = g - ℓ f` satisfies `f DG = G Df`, so by the Wronskian criterion
  `mul_eq_mul_of_wronskian_eq_zero` (module `Langlands.Analysis.SeveralComplex.EntireIdentity`)
  `G = κ f` for a constant `κ`.
- `eq_of_fderiv_eq`: differentiate the functional equation
  `θ (x + u) = H.factor u x θ x` at a point `x₀` with `θ x₀ ≠ 0`, apply it to `v`, and
  substitute the hypothesis on both sides:
  `(ℓ (x₀ + u) + κ) H.factor u x₀ θ x₀ = H.factor u x₀ (π H(v, u) θ x₀ + (ℓ x₀ + κ) θ x₀)`.
  Cancelling the nonzero factor `H.factor u x₀ θ x₀` gives `ℓ u = π H(v, u)`.
- `eq_zero_of_forall_mem_eq`: the real linear map `ℓ - π H(v, ·)` vanishes on `Λ`, which spans
  `ℂ^d` over `ℝ` (`IsZLattice.span_top`), so `ℓ = π H(v, ·)` on all of `ℂ^d`. Since `ℓ` is
  complex linear and `H(v, ·)` is conjugate linear,
  `i π H(v, v) = ℓ(i v) = π H(v, i v) = -i π H(v, v)`, so `H(v, v) = 0` and `v = 0` by
  positivity.
- `eq_zero_of_forall_fderiv_eq_mul`: take the nonzero theta function `θ` of `H` from
  `exists_mem_ne_zero` (module `Langlands.AbelianScheme.ThetaFunctions.Existence`) and put
  `θ' = Dθ(·) v`, which is holomorphic (`differentiableOn_fderiv_apply`, module
  `Langlands.Analysis.SeveralComplex.LineDerivative`). For `s = 3 z₀` and all `x, y`, the
  hypothesis applied to the triple product with `a = z₀ - x`, `b = z₀ - y` (a theta function of
  `3 H` by `tripleProduct_mem`), with its derivative computed by the product rule, is the
  identity of the general lemma with `f = θ` and `g = θ'`. Hence `θ' = (ℓ + κ) θ`;
  `eq_of_fderiv_eq` gives `ℓ u = π H(v, u)` on `Λ`, and `eq_zero_of_forall_mem_eq` gives
  `v = 0`.

## Relation to the source

D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970, Chapter I, §3, proof of the theorem of Lefschetz,
printed pp. 32–33. Mumford supposes that a nonzero tangent vector `∑ αᵢ ∂/∂zᵢ` at `z₀` maps to
`0`, so that `α₀ φ(z₀) + ∑ αᵢ ∂φ/∂zᵢ(z₀) = 0` for every section `φ` of `L(3H, α³)`; with
`f = D(log θ)` he obtains `f(z₀ - a) + f(z₀ - b) + f(z₀ + a + b) = -α₀`, concludes that `f` is
an affine linear function, integrates to `θ(z + λα) = e^{cλ² + λ f(z)} θ(z)`, and derives a
contradiction as in the proof of injectivity. This module follows the same route with
holomorphic functions only: the triple identity for `θ' = Dθ(·) v` replaces the identity for the
logarithmic derivative, the Wronskian argument of `exists_eq_linear_add_mul_of_sum_eq` shows
that `θ'/θ` is affine linear, and the contradiction comes from comparing with the derivative of
the functional equation of `θ` (`eq_of_fderiv_eq`, `eq_zero_of_forall_mem_eq`) instead of
integrating along the line `z + λ α`.
