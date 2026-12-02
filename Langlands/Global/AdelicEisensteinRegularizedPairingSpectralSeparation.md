# Separation by a monic central operator

`exists_closed_exception_of_monic_center_operator` gives a determinant test
for an operator that is monic in one scalar parameter and maps into a
finite-dimensional complex algebra and proves
`MonicCenterOperatorSeparationStatement`. It gives the algebraic and topological
part of the disjointness argument in E. Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, Clay Math. Proc. 13
(2011), Proposition 5, p. 323.

The determinant is taken on left multiplication by the image of the
operator. Continuity of the scalar matrix entries makes its zero set
closed. On each real line in the parameter set on which only the monic
variable changes, this determinant is a nonzero polynomial in that
variable. The proof verifies nonvanishing by substituting the reciprocal
variable and clearing the leading power. The resulting matrix is the
identity at zero, so its determinant tends to one there. A nonconstant
affine change of variable on the line takes only finitely many values to
roots. Continuity of the line then gives relative density of the good
parameters in the specified set.

At a good parameter, multiplication by the operator's image is
injective on the range subalgebra, which is finite-dimensional. It is
therefore surjective there. Lifting a preimage of the unit through the
algebra map gives the right factor used in the theorem.

`continuous_centerShift_observation` obtains the required entrywise
continuity for the shifted centre maps. The scalar observation extends
linearly from the centre to the whole enveloping algebra. The theorem
`exists_mvPolynomial_shift_apply` expresses its value on a shifted element
as a polynomial in evaluations of the shifting Lie-algebra character.
Continuity follows by induction on that polynomial.

`exists_mul_action_eq_self_of_power_relation` turns a polynomial relation
with nonzero constant coefficient into an explicit right factor in the
operator algebra. The proof splits off the constant term and divides by
its coefficient. The factor works on all vectors satisfying the same
relation. In a commutative operator algebra,
`exists_mul_action_eq_self_of_finite_power_relations` multiplies the finitely
many annihilating polynomials and applies the same argument to their
product.

`exists_monic_expression_of_finset_prod` writes a product of finitely many
operator polynomials, each monic in a common scalar, as one monic
expression in that scalar. It multiplies over the coefficient ring and
uses the coefficients of the product with the usual monic expansion.
