# Analyticity in lifted exponential coordinates

This module considers a scalar coefficient linear in a test vector and
assumes a derivative rule along right multiplication by lifted
exponentials. The coordinate translation formula for `coverProductChart`
gives its partial derivatives in terms of other test vectors and the
adjoint coefficients of the product chart in the base group.

The partial derivative identities give smoothness. Inverting the chart
Jacobian identifies differentiation along each of the analytic chart
vector fields with the action of the corresponding Lie algebra element
on the test vector. A polynomial relation for the sum of squares of the
basis directions then supplies a scalar elliptic equation near the
origin. The proof applies `analyticOnNhd_of_squareSum_polynomial` to the
functions indexed by words in the basis directions.
