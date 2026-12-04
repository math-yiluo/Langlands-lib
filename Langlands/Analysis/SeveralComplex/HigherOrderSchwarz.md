# Schwarz's lemma for functions vanishing to high order

Module `Langlands.Analysis.SeveralComplex.HigherOrderSchwarz`, namespace
`Langlands.Analysis.SeveralComplex`. It imports only Mathlib.

The module proves Schwarz's lemma of order `n`: a holomorphic function whose
Taylor expansion at the centre of a ball has no terms of order below `n` is
bounded on the ball by its maximum on the boundary sphere times the `n`-th power
of the relative distance to the centre. It also turns the diagonal terms of a
Taylor expansion in finitely many complex variables into homogeneous
polynomials, so that the vanishing of the low-order terms becomes a finite
system of linear conditions.

## Results

### Schwarz's lemma of order `n` in one variable

`norm_le_mul_norm_pow_of_hasSum`. Let `g : ℂ → ℂ` and `a : ℕ → ℂ` with

- `g μ = ∑ₘ μ ^ m • a m` (as a `HasSum`) for all `μ` in a neighbourhood of `0`,
- `a m = 0` for every `m < n`,
- `g` complex differentiable on the closed unit disc (`DifferentiableOn ℂ g
  (closedBall 0 1)`),
- `‖g μ‖ ≤ M` for every `μ` on the unit circle (`sphere 0 1`).

Then `‖g μ‖ ≤ M * ‖μ‖ ^ n` for every `μ` with `‖μ‖ ≤ 1`.

Proof. The hypothesis gives `g` the power series `ofScalars ℂ a` at `0`
(`hasFPowerSeriesAt_iff`). Let `h` be the `n`-fold iterated slope
`(swap dslope 0)^[n] g`. Since the first `n` coefficients vanish, Mathlib's
`pow_sub_smul_iterate_dslope_of_zero` (with the coefficients of the iterated
slope computed by `HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope`)
gives `g z = z ^ n • h z` for every `z`. Each slope stays differentiable on the
closed disc (`Complex.differentiableOn_dslope`, the disc being a neighbourhood
of `0`), so the maximum modulus principle
(`Complex.norm_le_of_forall_mem_frontier_norm_le` on the open unit ball) bounds
`‖h μ‖` by its maximum on the circle, where `‖h z‖ = ‖g z‖ ≤ M`. Hence
`‖g μ‖ = ‖μ‖ ^ n * ‖h μ‖ ≤ M * ‖μ‖ ^ n`.

### Schwarz's lemma of order `n` in several variables

`norm_le_mul_div_pow_of_iteratedFDeriv_eq_zero`. Let `E` be a complex normed
space, `F : E → ℂ`, `c : E`, `R > 0` and `n ≠ 0`, and assume

- `F` is analytic at every point of `closedBall c R`,
- `iteratedFDeriv ℂ m F c (fun _ => v) = 0` for every `m < n` and every
  `v : E` (the diagonal terms of the Taylor expansion at `c` of order below `n`
  vanish),
- `‖F y‖ ≤ M` for every `y` on the sphere `sphere c R`.

Then `‖F w‖ ≤ M * (‖w - c‖ / R) ^ n` for every `w ∈ closedBall c R`.

Proof. The case `w = c` is the vanishing of the order-zero term. Otherwise
put `d = ‖w - c‖` and `v = (R / d) • (w - c)`, a vector of norm `R`, and
restrict `F` to the complex line `g μ = F (c + μ • v)`. The Taylor expansion of
`F` at `c` (`HasFPowerSeriesOnBall.hasSum_iteratedFDeriv`), together with the
homogeneity `D^m F(c)(μ v, …, μ v) = μ ^ m D^m F(c)(v, …, v)`
(`ContinuousMultilinearMap.map_smul_univ`), gives
`g μ = ∑ₘ μ ^ m • (m!)⁻¹ D^m F(c)(v, …, v)` near `0`, with vanishing terms below
order `n`. The line maps the closed unit disc into `closedBall c R` and the unit
circle onto points of `sphere c R`, so the one-variable lemma applies to `g`;
evaluating at `μ₀ = d / R` (real, `‖μ₀‖ ≤ 1`, `g μ₀ = F w`) gives the bound.

The proof works along complex lines, so it uses only the analyticity of `F` at
each point of the closed ball and the Taylor expansion at the centre; it needs
no uniform radius of convergence on the ball.

### Diagonal terms as polynomials

- `diagonalPolynomial t m` is the `ℂ`-linear map from continuous
  `m`-multilinear forms `q` on `Fin t → ℂ` to polynomials in `t` variables,
  `q ↦ ∑ over r : Fin m → Fin t of q (e (r 0), …, e (r (m-1))) * X (r 0) ⋯ X (r (m-1))`,
  where `e i = Pi.single i 1` is the `i`-th standard basis vector.
- `eval_diagonalPolynomial`: evaluating `diagonalPolynomial t m q` at `v` gives
  `q (v, …, v)`. Proof: expand `v = ∑ v l • e l` and use multilinearity
  (`ContinuousMultilinearMap.map_sum`, `map_smul_univ`).
- `isHomogeneous_diagonalPolynomial`: `diagonalPolynomial t m q` is homogeneous
  of degree `m`.

Thus the condition "the diagonal Taylor term of order `m` vanishes" is the
vanishing of the coefficients of one homogeneous polynomial of degree `m`, a
finite family of linear conditions on `q`.

## Provenance

Schwarz's lemma of order `n` (a holomorphic function on the unit disc vanishing
to order `n` at the centre and bounded by `M` satisfies `|g(μ)| ≤ M |μ|ⁿ`) is
classical. Its several-variable form along complex lines is the analytic input
of the counting argument in Siegel's theorem that the meromorphic functions on a
compact connected complex manifold of dimension `n` have transcendence degree
at most `n`; the module
`Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension` uses it for such a
count. The statements and proofs here are self-contained derivations from
Mathlib's one-variable complex analysis and power series; they follow no
particular text.
