# Polynomials of bounded degree on the fibres of projective space

This module holds the elementary complex analysis and linear algebra used to identify the
holomorphic sections of the twist `𝒪(D)` on a fibre `ℙⁿ(ℂ)` with the forms of degree `D`. It
imports only Mathlib. All declarations live in the namespace
`Langlands.Cohomology.ArtinComparison.TwistFrames`.

## Entire functions of polynomial growth

`exists_mvPolynomial_totalDegree_le_of_growth`: let `f : ℂ^ι → ℂ` be analytic at every point,
with `‖f x‖ ≤ C · max 1 ‖x‖ ^ d` for all `x`. Then `f` is the evaluation of a polynomial of total
degree at most `d`. This is the several-variable Liouville theorem.

The proof takes the power series `p` of `f` at `0`. For each `x`, the function
`g(z) = f(z • x)` of one variable is entire and satisfies `‖g z‖ ≤ C' ‖z‖ ^ d` for `‖z‖ ≥ 1`.
The Cauchy estimates on large circles (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`)
make its `k`-th derivative at `0` vanish for `k > d` (private lemma
`iteratedDeriv_zero_of_growth`). The Taylor series of `g` at `0` converges on all of `ℂ`
(`Complex.taylorSeries_eq_of_entire'`), and evaluated at `z = 1` this gives
`f x = ∑_{k ≤ d} p_k(x, …, x)`. Each term `p_k(x, …, x)` is the evaluation of a polynomial of
total degree at most `k`, the private `diagonalPoly`: expand the multilinear map in the
standard basis.

## Coefficients from values on a grid

`gridPoint t` is the point `(t₁, …, tₘ) ∈ ℂᵐ` for `t : Fin m → Fin (D + 1)`, a point of the
grid `{0, …, D}ᵐ`. `exists_coeff_eq_sum_eval_gridPoint` states that each coefficient of a
polynomial of total degree at most `D` in `m` variables is a fixed linear combination of the
values of the polynomial on this grid.

The proof restricts evaluation at the grid points to the finite-dimensional space of
polynomials of total degree at most `D` (`MvPolynomial.restrictTotalDegree`). This map is
injective by the combinatorial Nullstellensatz (`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`):
every variable has degree at most `D`, and the grid is a product of sets with `D + 1`
elements. A left inverse of the evaluation map (`LinearMap.exists_leftInverse_of_injective`)
then gives the coefficients as linear functions of the values.

## Forms of degree `D` and their dehomogenizations

`FibreExponent n D` is the type of exponent vectors `α : Fin (n + 1) → ℕ` with
`α₀ + ⋯ + αₙ = D` (`Finset.Nat.antidiagonalTuple (n + 1) D`), indexing the monomials of degree
`D` in `w₀, …, wₙ`. `tailExponent α` is the exponent `(α₁, …, αₙ)` of the dehomogenized
monomial `w^α / w₀^D`. It is injective (`tailExponent_injective`), and every exponent of total
degree at most `D` is of the form `tailExponent α` (`exists_tailExponent_eq`).

- `prod_insertNth_pow`: at `w = (1, z₁, …, zₙ)`, `w^α = z^{tailExponent α}`.
- `eval_eq_sum_fibreExponent`: a polynomial `p` of total degree at most `D` in `z₁, …, zₙ`
  satisfies `p(z) = ∑_α coeff_{tailExponent α}(p) · w^α` with `w = (1, z)`.
- `eq_zero_of_sum_fibreExponent`: if `∑_α c_α w^α = 0` at every `w = (1, z)`, then all
  `c_α = 0`. The sum is the evaluation of the polynomial `∑_α c_α z^{tailExponent α}`, whose
  coefficients are the `c_α` because `tailExponent` is injective.
- `exists_coeff_eq_sum_gridPoint`: there are complex numbers `μ_{α,t}` such that for every
  family `c`, `c_α = ∑_t μ_{α,t} ∑_β c_β w_t^β` with `w_t = (1, gridPoint t)`. So the coefficients
  of a form of degree `D` are fixed linear combinations of its values at the points
  `(1, t)`, `t ∈ {0, …, D}ⁿ`. This combines `exists_coeff_eq_sum_eval_gridPoint` with
  `eval_eq_sum_fibreExponent`.
