# Weierstrass division for convergent power series

`exists_eq_sum_mul_add_of_regular` is a simultaneous Weierstrass division theorem. Take distinct
variables `t j` (`j < k`), exponents `a j` and a set `W` of other variables. Let `g j` be
convergent series with the following properties: modulo the ideal of the `W`-variables, `g j`
has no monomial of `X (t j)`-degree `< a j`; and the coefficient of `X (t j) ^ a j` in `g j` is
nonzero. Then every convergent `F` can be written `F = ∑ j, Q j * g j + R` with `Q j`, `R`
convergent. The remainder `R` is reduced (`IsReduced t a`): each of its monomials has
`X (t j)`-degree `< a j` for every `j`.

## Proof

This is the classical iterative proof of Weierstrass division; see for example Grauert and
Remmert's or Gunning and Rossi's treatment of the division theorem.

1. The monomials of a series `K` are split lexicographically (`splitPart`, `reducedPart`). The
   first part has `X (t 0)`-degree `≥ a 0`; the next has `X (t 1)`-degree `≥ a 1` among the
   remaining monomials; and so on. What is left is reduced.
2. In the `j`-th part, `X (t j) ^ a j` is replaced using `g j`. This writes `K` as a combination
   of the `g j`, a reduced part and an error term of higher degree in the `W`-variables.
3. Rescaling the radii of the `W`-variables makes the error at most half the size of `K` in the
   weighted norm (`exists_radius_le_family`, `pnorm_le_mul_of_coeff_eq_zero`).
4. The iteration converges coefficientwise. `VanishesBelow` and `stableLimit` track the orders,
   and the geometric bounds show that the limits are convergent.

`partialDegree W β` is the total degree of a multi-index `β` in the variables of `W`.
