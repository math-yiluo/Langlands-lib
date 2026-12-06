# Cancellation of vanishing denominators of restricted presentations

The module `Langlands.Representation.NormalizedIntertwining.RestrictedCancellation` proves a
criterion for the holomorphy at a point of a family restricted along an affine parameter map
(`IsHolomorphicAt (IsRestrictedPresentation IsPresentation θ₀) s`, module `Basic`). The
criterion asks that near `s`, the numerator of every restricted presentation vanish wherever
its denominator does.

Mœglin and Waldspurger use this principle in *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22,
1989), §§I.8 and I.11. There an operator family is holomorphic at `s` because it factors near
`s` through maps that are holomorphic there. In the Library's language of presentations, the
factorization shows that numerators vanish on the zeros of the denominators near `s`. The
present theorem then removes these zeros from the denominator.

## Statement

`isHolomorphicAt_restricted_of_vanishing` assumes the following.

- `θ₀ : ℂ^n → ℂ^ι` is affine with integer linear coefficients and arbitrary complex constant
  terms (`hθ₀`).
- The composites `t ↦ θ(θ₀ t)` and `t ↦ θ'(θ₀ t)` of the family's parameter maps with `θ₀`
  are affine with integer linear coefficients and complex constant terms (`hθ`, `hθ'`).
- `U` is an open set containing `s`.
- The restricted family has some presentation (`hex`).
- For every restricted presentation `Q` and every `t ∈ U`, if `Q.denAt t = 0` then
  `Q.num t = 0` (`hvan`).

The conclusion is that some restricted presentation has a denominator that does not vanish at
`s`.

## Proof

The two auxiliary results are `exists_irreducible_factor_eval_eq_zero`, which says that a
nonzero polynomial vanishing at a point has an irreducible factor vanishing there (induction
over irreducible factors, `WfDvdMonoid.induction_on_irreducible`), and
`totalDegree_pos_of_irreducible`, which says that such a factor is not constant.

The proof is by strong induction on the total degree of a polynomial `R`. By
`exists_parameterPolynomial` (module `ParameterPolynomialCoordinates`), every restricted
presentation `Q` satisfies `Q.den · ∏ c_i^{M_i} = R(c)` for some `M` and `R`. Suppose that
`Q.den` vanishes at `s`.

1. `R(q^{-s}) = 0`, because the monomial `∏ q^{-s_i M_i}` does not vanish. Also `R ≠ 0`,
   because `Q.den` has a nonzero value. So `R = q R'` with `q` irreducible and
   `q(q^{-s}) = 0`.
2. `exists_regular_quotient_of_dvd` gives `Q.den = q(c) · b₀` with
   `b₀ · ∏ c_i^{M_i} = R'(c)`.
3. Every zero `t ∈ U` of `q(q^{-t})` is a zero of `R(q^{-t})`, hence of `Q.den`. By `hvan`,
   `Q.num t = 0` there. So every scalar test of the fixed numerator (`fixedNumerator`) vanishes
   there. By `exists_regular_quotient_of_vanishing`, each test is `q(c)` times a regular
   function. `exists_polynomial_operator_quotient_of_parameter_tests` then writes the fixed
   numerator as `q(c) · A` with `A` polynomial.
4. `RationalFamily.exists_quotient` (module `AffineQuotientPresentation`) gives a presentation
   `Q'` with denominator `b₀` and `Q.num = q(c) · Q'.num`. `isRestrictionOf_of_smul` shows
   that `Q'` restricts the same full presentation as `Q`, so `Q'` is again a restricted
   presentation.
5. `totalDeg R' < totalDeg R`, by `MvPolynomial.totalDegree_mul_of_isDomain` and step 1. The
   induction hypothesis applies to `Q'`.
