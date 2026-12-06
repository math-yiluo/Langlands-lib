# Polynomial coordinates on the parameter characters

The module `Langlands.Representation.NormalizedIntertwining.ParameterPolynomialCoordinates`
describes the regular functions `RegularFunction T ι` of the unramified parameter characters
of `(F^×)^ι` (module `Basic`) as Laurent polynomials in the coordinates
`c_i(χ) = χ(ϖ e_i)`, where `ϖ` is the uniformizer and `e_i` the `i`-th coordinate. At the
parameter character `χ_t` the coordinates are `q^{-t_i}`, with `q` the residue cardinality.
The module then proves the facts about these regular functions that cancelling a denominator
in several variables needs: a divisibility theorem, the identity theorem for polynomial vector
families, and the division of a polynomial operator family by a regular factor.

Mœglin and Waldspurger (*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22, 1989, §I.1)
twist the inducing blocks by the characters `|det|^{s_i}` and study the meromorphic
intertwining families in these parameters. The value of such a twist at the uniformizer is
`q^{-s_i}`, which is the coordinate used here. The Laurent description of the regular algebra
is not taken from that source. It is derived in this module from the Library's algebra of
character evaluations (module `Basic`), whose rationality statement for intertwining operators
is cited there from Waldspurger, *La formule de Plancherel pour les groupes p-adiques*
(J. Inst. Math. Jussieu 2, 2003), §IV.1. The module `SliceLaurentCoordinates` treats the case
of one variable.

## Coordinates

- `parameterCoordinate T χ i : ℂˣ` is `χ(ϖ e_i)`. By `parameterCharacter_mulSingle`, the
  restriction of `χ` to the `i`-th factor is the unramified character with value
  `parameterCoordinate T χ i` at `ϖ` (`PadicField.TopologicalData.eq_unramifiedCharacter`).
- `parameterCharacter_eq_prod`: `χ(x) = ∏_i c_i(χ)^{ord(x_i)}`. Write `x` as the product of its
  coordinates `Pi.mulSingle i (x i)` and use the previous item.
- `parameterSpectral T t i = exp(-t_i log q)`, which is `q^{-t_i}`.
  `coe_parameterCoordinate_parameterPoint` shows that it is the coordinate `c_i(χ_t)`.
- `parameterPoint_surjective`: every parameter character is some `χ_t`. Take
  `t_i = -log(c_i(χ)) / log q`. Then `χ_t` and `χ` have the same coordinates, hence the same
  values by `parameterCharacter_eq_prod`.
- `isOpenMap_parameterSpectral`: the map `t ↦ (q^{-t_i})_i` is open, being a product of
  copies of `z ↦ exp(-z log q)`.

## Regular functions as Laurent polynomials

- `parameterRegularCoordinate T i` is `c_i`, a unit of the regular algebra. It is the
  evaluation at `ϖ e_i`, and its inverse is the evaluation at `ϖ^{-1} e_i`. Its values are
  given by `parameterRegularCoordinate_val` and `parameterRegularCoordinate_inv_val`.
- `parameterPolynomialEval T : MvPolynomial ι ℂ →ₐ[ℂ] RegularFunction T ι` substitutes the
  coordinates. `parameterPolynomialEval_val` gives its value at `χ`, and
  `regularEval_parameterPolynomialEval` gives its value `R(q^{-t})` at `χ_t`.
- `exists_parameterPolynomial`: for every regular function `b` there are exponents `M` and a
  polynomial `R` with `b(χ) · ∏_i c_i(χ)^{M_i} = R(c(χ))` for all `χ`. The proof is by
  induction over the generators of the adjoined algebra. A generator `χ ↦ χ(x)` is
  `∏_i c_i^{ord(x_i)}` by `parameterCharacter_eq_prod`, and multiplying by
  `∏_i c_i^{max(0, -ord(x_i))}` clears the negative exponents. Sums and products add the
  exponents.
- `exists_regular_quotient_of_dvd`: if `b · ∏ c_i^{M_i} = R(c)` and `R = q R'`, then
  `b = q(c) · a` for the regular function `a = R'(c) · ∏ c_i^{-M_i}`, and
  `a · ∏ c_i^{M_i} = R'(c)`.
- `exists_regular_quotient_of_vanishing` (for `ι = Fin n`): let `q` be an irreducible
  polynomial, `U` an open set, and `s ∈ U` with `q(q^{-s}) = 0`. If a regular function `b`
  vanishes at every `t ∈ U` with `q(q^{-t}) = 0`, then `b = q(c) · a` with `a` regular. Write
  `b · ∏ c_i^{M_i} = R(c)`. If `q` did not divide `R`, the Library theorem
  `Plancherel.mvPolynomial_exists_zero_eval_ne_zero`, applied to the open image of `U` under
  `t ↦ q^{-t}`, would give a zero of `q` in that image at which `R` does not vanish. This
  contradicts the hypothesis on `b`. So `q ∣ R`, and the previous item applies.

## Polynomial families

The families here are the Library's polynomial families on the set of all parameter
characters (`UnramifiedOperatorFamily.IsPolynomialOn` and `IsPolynomialOperatorOn`).

- `polynomial_eq_of_parameter_smul_eq`: let `d` be a regular function with `d(χ_t) ≠ 0` for
  some `t`. Two polynomial vector families `f`, `g` with `d(χ_t) f(χ_t) = d(χ_t) g(χ_t)` for
  all `t` are equal. For a linear form `ℓ`, the functions `t ↦ ℓ(f(χ_t))` and
  `t ↦ ℓ(g(χ_t))` are values of regular functions, so they are continuous
  (`analyticOnNhd_regularEval`). They agree on the dense set where `d(χ_t) ≠ 0`
  (`dense_regularEval_ne_zero`), hence everywhere. Linear forms separate vectors, and
  `parameterPoint_surjective` covers all characters. No topology on the vector space is
  used.
- `exists_polynomial_operator_quotient_of_parameter_tests`: let `N` be a polynomial operator
  family. Suppose every scalar test `χ ↦ ℓ(N(χ)v)` is `d` times a regular function, where
  `d(χ_t) ≠ 0` for some `t`. Then `N = d · Q` with `Q` a polynomial operator family. For each
  `v`, the Library's `exists_polynomial_quotient_of_linear_tests` gives a polynomial vector
  quotient. The previous item shows that these quotients are additive and homogeneous in `v`.
  The argument is that of the Library's `exists_polynomial_operator_quotient_of_linear_tests`,
  with the density hypothesis on characters replaced by density in the complex parameters.
