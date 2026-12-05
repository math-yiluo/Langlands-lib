# Simple roots of polynomials with polynomial coefficients

Let `μ` be a polynomial in one variable `t` whose coefficients are complex polynomials
in `c ∈ ℂ^ι`, with `ι` a finite type. Write `μ(c, t)` for
`(μ.map (MvPolynomial.eval c)).eval t`.

- `analyticAt_eval_map_eval`: `(c, t) ↦ μ(c, t)` is analytic everywhere. It is a finite
  sum of products of polynomial functions of `c` with powers of `t`.
- `exists_analyticAt_eq_of_eval_eq_zero`: this is the implicit function theorem for a
  simple root. If `t₀` is a root of `μ(c₀, ·)` and the derivative of `μ(c₀, ·)` does not
  vanish at `t₀`, then there is a function `φ`, analytic at `c₀` with `φ(c₀) = t₀`, such
  that every point `(c, t)` near `(c₀, t₀)` with `μ(c, t) = 0` has `t = φ(c)`.

## Proof

Consider `F(c, t) = (c, μ(c, t))`. Its derivative at `(c₀, t₀)` is
`(u, s) ↦ (u, D(u, s))`, where `D` is the derivative of `μ`. In the `t`-direction `D`
equals the derivative of the one-variable polynomial `μ(c₀, ·)` at `t₀`
(`Polynomial.hasDerivAt`), which is nonzero. Hence the derivative of `F` is injective
and therefore a linear automorphism. Since `F` is analytic, it has a strict derivative.
`HasStrictFDerivAt.toOpenPartialHomeomorph` then gives a local homeomorphism `Φ`, and
`OpenPartialHomeomorph.analyticAt_symm'` makes its inverse analytic at `(c₀, 0)`. Put
`φ(c)` equal to the second component of `Φ⁻¹(c, 0)`. If `(c, t)` lies in the source of
`Φ` and `μ(c, t) = 0`, then `Φ(c, t) = (c, 0)`, so `(c, t) = Φ⁻¹(c, 0)` and `t = φ(c)`.
