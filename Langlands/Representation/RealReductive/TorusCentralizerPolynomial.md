# Polynomial elimination and continuation

Let `N` be a subspace of a finite-dimensional real algebra `A`. For linear maps
`P : A →ₗ[ℝ] N` and `Q : A →ₗ[ℝ] A`, `eliminationMap P x` is the linear map
`Tₓ : y ↦ P(yx)` on `N`. A solution of `Tₓ y = -P(x)` gives
`P((1 + y)x) = 0`. The projection used in the centralizer argument is
`Q((1 + y)x)`.

`exists_eliminationNumerator` uses a basis of `N` to construct the matrix of
`Tₓ` over the ring of polynomial functions on `A`. Its determinant is `d(x)`,
and its adjugate times the vector of `-P(x)` gives the coordinates of a
polynomial numerator for `y`. Evaluating these coordinates at any `x` admitting
a solution yields the coordinates of `d(x)y`, by the identity
`adj(Tₓ) Tₓ = d(x) I`. Applying `Q` to the product with `x` produces the numerator
`F(x) = d(x) Q((1 + y)x)`. The determinant is nonzero whenever `Tₓ` is bijective.
The numerator identity holds even at singular `Tₓ` when a solution exists.

`exists_polynomial_substitution` pulls a polynomial `p` back along this
expression with denominators cleared. Induction over linear functionals,
constants, sums and products gives a polynomial `q` and a natural number `n`
with `q(x) = d(x)^n p(z)` whenever `F(x) = d(x) z`.

`polynomial_zero_on_identityComponent` uses an analytic curve from the identity
to an arbitrary point of the identity component. The curve comes from the
exponential-generation argument in `LinearLieGroup.AnalyticHaarNull`. A
polynomial composed with this curve is real analytic. Vanishing near the
identity gives vanishing near the initial parameter, and the real analytic
identity theorem gives vanishing at the endpoint.

## Origin

Cramer's rule gives an explicit elimination suited to the negative-factor and
nonnegative-factor decomposition. In the matrix setting the corresponding
open cell is described in Conrad–Gabber–Prasad, *Pseudo-reductive groups*,
second edition, Example 2.1.1 and Proposition 2.1.2, printed pp. 45–48. The
polynomial clearing identity and analytic continuation apply directly to the
ambient polynomial-function algebra used for the real hull.

- `conrad-gabber-prasad-2015-pseudo-reductive`, SHA-256 `1b77af44c90211db9a3efa50896a3722f4fd2df332b7ce2ec52202eb243e7f54`.
