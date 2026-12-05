# A nonzero theta function

Module `Langlands.AbelianScheme.ThetaFunctions.Existence`, namespace
`Langlands.AbelianScheme` (the first result) and `Langlands.AbelianScheme.ThetaForm` (the
rest).

`Λ` is a `ℤ`-submodule of `Fin d → ℂ`, `H : ThetaForm Λ` (module
`Langlands.AbelianScheme.ThetaFunctions.Basic`), and from `summable_seriesTerm` on `Λ` is
assumed discrete (`DiscreteTopology Λ`).

## Definitions

- `H.seriesTerm z l = exp (-π H(z, l) - π/2 H(l, l))` for `z ∈ ℂ^d` and `l ∈ Λ`; this is
  `(H.factor l z)⁻¹`.
- `H.theta0 z = ∑' l : Λ, H.seriesTerm z l`, the basic theta series
  `θ₀(z) = ∑_{l ∈ Λ} exp (-π H(z, l) - π/2 H(l, l))`.

## Results

- `summable_exp_mul_norm_sub_sq`: for a discrete `Λ`, a real `B` and `c > 0`, the family
  `l ↦ exp (B ‖l‖ - c ‖l‖²)` over `Λ` is summable.
- `norm_seriesTerm`, `norm_seriesTerm_le`: `‖H.seriesTerm z l‖` equals
  `exp (-π Re H(z, l) - π/2 Re H(l, l))` and, given bounds `‖H x y‖ ≤ C ‖x‖ ‖y‖` and
  `c ‖x‖² ≤ Re H(x, x)`, is at most `exp (π C ‖z‖ ‖l‖ - π/2 c ‖l‖²)`.
- `hasFDerivAt_seriesTerm`: the derivative of `z ↦ H.seriesTerm z l` is
  `H.seriesTerm z l • (-π H(·, l))`.
- `summable_seriesTerm`, `hasFDerivAt_theta0`, `differentiable_theta0`: the series converges
  for every `z`, can be differentiated term by term, and `θ₀` is entire.
- `seriesTerm_add`: for `l, μ ∈ Λ`,
  `H.seriesTerm (z + μ) (l - μ) = H.factor μ z * H.seriesTerm z l`.
- `theta0_add`, `theta0_mem`: `θ₀(z + μ) = H.factor μ z * θ₀(z)` for `μ ∈ Λ`, so `θ₀` belongs to
  `H.thetaSpace`.
- `theta0_zero_ne_zero`: `θ₀(0) ≠ 0`. `exists_mem_ne_zero`: `H.thetaSpace` contains a nonzero
  function.
- `exists_tripleProduct_ne_zero`: if `f ∈ H.thetaSpace` is not identically zero, then for every
  `z₀` there are `a, b` with `f (z₀ - a) * f (z₀ - b) * f (z₀ + a + b) ≠ 0`.
- `exists_mem_scale_three_ne_zero`: for every `z₀` some theta function of `3 H` does not vanish
  at `z₀`.

## Proofs

- `summable_exp_mul_norm_sub_sq`: with `n = rank Λ + 1`, Mathlib's
  `ZLattice.summable_norm_pow_inv` gives the summability of `‖l‖^{-n}` over the nonzero lattice
  vectors. For `t = ‖l‖ > 0`, `tⁿ ≤ n! eᵗ` and `(B + 1) t - c t² ≤ (B + 1)² / (4c)` give
  `exp (B t - c t²) ≤ n! exp ((B + 1)² / (4c)) t^{-n}`, so the family is dominated by a constant
  multiple of a summable family outside the single point `0`.
- Convergence and holomorphy of `θ₀`: `exists_bound` and `exists_pos` of `ThetaForm` give
  `C` and `c > 0` with the bounds above, so the terms are dominated by
  `exp (π C ‖z‖ ‖l‖ - π/2 c ‖l‖²)`. On the ball of radius `1` around `z₀`, with `R = ‖z₀‖ + 1`,
  the norms of the derivatives of the terms are at most
  `π C ‖l‖ exp (π C R ‖l‖ - π/2 c ‖l‖²) ≤ π C exp ((π C R + 1) ‖l‖ - π/2 c ‖l‖²)`, which is
  summable. Mathlib's `hasFDerivAt_tsum_of_isPreconnected` then differentiates the series term
  by term.
- `seriesTerm_add`: expanding with the linearity of `H`, the exponent of the left side minus
  the sum of the exponents on the right is `π/2 (H(l, μ) - H(μ, l)) = i π Im H(l, μ)`. Since
  `Im H(l, μ) = 2k` is an even integer, this is `2 π i k`, and the exponentials agree.
- `theta0_add`: reindex the sum over `Λ` by `l ↦ l - μ` (`Equiv.subRight`) and apply
  `seriesTerm_add` term by term.
- `theta0_zero_ne_zero`: `θ₀(0) = ∑_{l ∈ Λ} exp (-π/2 H(l, l))` is a convergent sum of positive
  real numbers, hence positive.
- `exists_tripleProduct_ne_zero`: choose `x` with `f x ≠ 0` and put `a = z₀ - x`, so
  `f (z₀ - a) ≠ 0`. The entire functions `b ↦ f (z₀ - b)` and `b ↦ f (z₀ + a + b)` are not
  identically zero, so their nonvanishing sets are dense and open (`dense_ne_zero`, module
  `Langlands.Analysis.SeveralComplex.EntireIdentity`) and have a common point `b`.
- `exists_mem_scale_three_ne_zero`: apply the previous item to `θ₀` and use
  `tripleProduct_mem`.

## Relation to the source

D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970, Chapter I, §3. In the proof of the theorem of
Lefschetz (printed p. 30), Mumford takes a nonzero section `θ` of `L(H, α)`, which exists by
the dimension formula proved earlier in §3, chooses `a, b` with
`θ(z₀ - a) θ(z₀ - b) θ(z₀ + a + b) ≠ 0`, and concludes that the sections of `L(3H, α³)` have no
common zero. This module follows that argument, but obtains the nonzero section directly as
the series `θ₀`, which is the Poincaré series `∑_{l ∈ Λ} (H.factor l z)⁻¹` of the constant
function `1`; it converges because `H` is positive definite. The module does not compute the
dimension of `H.thetaSpace`.
