# Counting sections of a line bundle that vanish along holomorphic parametrizations

Module `Langlands.Analysis.SeveralComplex.LineBundleSectionCounting`, namespace
`Langlands.Analysis.SeveralComplex.LineBundleSectionCounting`. It imports
`Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension` (for
`eval_smul_of_isHomogeneous` and `analyticAt_eval`, and through it the higher-order
Schwarz lemma `norm_le_mul_div_pow_of_iteratedFDeriv_eq_zero` and the polynomials
`diagonalPolynomial` of `Langlands.Analysis.SeveralComplex.HigherOrderSchwarz`) and
`Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`.

## Setting

A finite type `C` indexes closed balls `closedBall (z c) (R c)` in `Fin t → ℂ` with
`R c > 0`. On the ball of `c` there are functions `g c i : (Fin t → ℂ) → ℂ`,
`i : Fin r`, analytic at every point of the closed ball. The transition hypothesis
`htr` with a real constant `B` reads: for every `c` and every `w` in the closed ball
of `c` there are `c'`, a point `w'` of the closed half ball
`closedBall (z c') (R c' / 2)` and `μ : ℂ` with `‖μ‖ ≤ B` and
`g c i w = μ * g c' i w'` for all `i`.

Geometrically, `g c i` is the `i`-th of `r` holomorphic sections of a line bundle
`L` on a space `Y`, pulled back along a holomorphic parametrization `σ c` of a
piece of `Y` and written in a local trivialization of `L`. The hypothesis says
that the half balls already parametrize every point reached by the full balls
(`σ c w = σ c' w'`), and `μ` is the transition function of `L` between the two
trivializations at that point, bounded by `B`.

## Results

### Upper bound

`exists_kernel_le_vanishing`. In the setting above, if `B ^ k ≤ 2 ^ m`, there is a
`ℂ`-linear map
`T : MvPolynomial (Fin r) ℂ →ₗ[ℂ] (C × (Fin t → Fin (m + 1)) → ℂ)` such that every
`Q` homogeneous of degree `k` with `T Q = 0` satisfies
`eval (fun i => g c i w) Q = 0` for every `c` and every `w` in the closed ball of
`c`.

Proof. Put `F_{Q,c}(w) = eval (fun i => g c i w) Q`, analytic on the closed ball
of `c` (`analyticAt_eval`). The map `T` sends `Q` to the coefficients, at the
exponent vectors `d` with entries at most `m`, of `diagonalPolynomial t (∑ d i)`
applied to the `(∑ d i)`-th iterated derivative of `F_{Q,c}` at `z c`; it is
linear in `Q` (`iteratedFDeriv_add_apply`, `iteratedFDeriv_const_smul_apply`).
Every exponent vector of total degree at most `m` has entries at most `m`, so
`T Q = 0` makes all diagonal Taylor terms of order at most `m` of every
`F_{Q,c}` at `z c` vanish (`eval_diagonalPolynomial`,
`isHomogeneous_diagonalPolynomial`).

Let `M` be the largest of the maxima of `‖F_{Q,c}‖` over the closed half balls
(`IsCompact.exists_isMaxOn`, `Finite.exists_max`). For `w` in the full ball of
`c`, the transition hypothesis and homogeneity (`eval_smul_of_isHomogeneous`)
give `F_{Q,c}(w) = μ ^ k * F_{Q,c'}(w')`, hence `‖F_{Q,c}(w)‖ ≤ B ^ k * M`. Schwarz's
lemma of order `m + 1` on the ball of radius `R c`
(`norm_le_mul_div_pow_of_iteratedFDeriv_eq_zero`) then bounds `‖F_{Q,c}‖` on the
half ball by `B ^ k * M * (1 / 2) ^ (m + 1) ≤ 2 ^ m * M * (1 / 2) ^ (m + 1) = M / 2`.
At the point where `M` is attained this gives `M ≤ M / 2`, so `M = 0`. Every point
of a full ball is related to a point of a half ball, where `F_{Q,c'}` vanishes,
so `F_{Q,c}` vanishes on the full balls. If `C` is empty there is nothing to
prove.

### Homogenization

For `e : Fin (n + 1) → Fin (J + 1)` and `k`, `homogenization k e` is the monomial
`X 0 ^ (k - ∑ i, e i) * ∏ i, X (i + 1) ^ (e i)` in `n + 2` variables.

- `isHomogeneous_homogenization`: if `(n + 1) * J ≤ k`, it is homogeneous of
  degree `k`.
- `eval_homogenization`: if `(n + 1) * J ≤ k` and `y 0 ≠ 0`, then
  `eval y (homogenization k e) = y 0 ^ k * ∏ i, (y (i + 1) / y 0) ^ (e i)`.

### Dependence of ratios

`exists_ne_zero_eval_ratio_eq_zero`. In the setting above with `t = n` and
`r = n + 2`, there is a nonzero `P : MvPolynomial (Fin (n + 1)) ℂ` such that
`eval (fun i => g c (i + 1) w / g c 0 w) P = 0` for every `c` and every `w` in the
closed ball of `c` with `g c 0 w ≠ 0`.

Proof. Choose `L` with `|B| < 2 ^ L` (`pow_unbounded_of_one_lt`) and put
`A = L * (n + 1) + 1`, `J = card C * A ^ n`, `k = (n + 1) * J` and `m = L * k`, so
that `B ^ k ≤ 2 ^ m`. Let `T` be the map of the upper bound for these `k` and `m`,
and let `Φ` send a coefficient vector `a : (Fin (n + 1) → Fin (J + 1)) → ℂ` to
`T (∑ e, a e • homogenization k e)`. Since `m + 1 ≤ A * (J + 1)`, the target of `Φ`
has dimension `card C * (m + 1) ^ n ≤ J * (J + 1) ^ n < (J + 1) ^ (n + 1)`, the
dimension of its source, so `Φ` has a nonzero kernel vector `a`
(`LinearMap.ker_ne_bot_of_finrank_lt`). The form `Q = ∑ e, a e • homogenization k e`
is homogeneous of degree `k` with `T Q = 0`, and `P = ∑ e, a e • X ^ e` (in `n + 1`
variables) is nonzero, since its coefficient at the exponent `e` is `a e`. Where
`g c 0 w ≠ 0`, `eval_homogenization` gives
`0 = eval (fun i => g c i w) Q = g c 0 w ^ k * eval (fun i => g c (i + 1) w / g c 0 w) P`,
hence the claim.

## Provenance

The argument is the counting step of Siegel's theorem that the meromorphic
functions on a compact connected complex manifold of dimension `n` have
transcendence degree at most `n` (C. L. Siegel, 1955): Schwarz's lemma of high
order on finitely many balls bounds the number of linear conditions for a form of
degree `k` in sections of a line bundle to vanish by a constant times `k ^ n`,
while the forms of degree `k` in `n + 2` sections are about `k ^ (n + 1)`. The
module `Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension` carries out
the same count for maps to projective space with ratio coordinates bounded by
`2`; here the line bundle is arbitrary and the transition functions are bounded
by an arbitrary constant `B`, which is absorbed by raising the Schwarz order to
`L * k`. The formulation and the statements are internal to the Library; the
proofs are self-contained derivations from Mathlib and the two Library modules
named above.
