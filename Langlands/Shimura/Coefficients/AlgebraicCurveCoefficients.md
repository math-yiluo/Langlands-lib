# Scalar coefficients and first-order evaluations of algebraic curves

`AlgebraicCurve.coefficient` extends a scalar functional along a
coefficient algebra. This operation commutes with evaluation and with
extracting the infinitesimal component over dual numbers. A constant
vector extends by the coefficient inclusion.

For polynomials the jet at `a` evaluates the variable at `a + ε`. Its
constant and infinitesimal components are evaluation at `a` and
evaluation of the formal derivative at `a`. Polynomial induction and
the product rule give the derivative identity. Laurent evaluation uses a
unit, and evaluation at all field units separates Laurent polynomials
over an infinite field. Multiplying by a power of the variable reduces
this to polynomial evaluation on nonzero field elements.

These are coefficient calculations for the first-order action of
`AlgebraicDifferential` along algebraic one-parameter subgroups.

Let `S` be an infinite extension field of the coefficient field. Suppose
the first-order value of a polynomial similitude curve at each scalar
parameter is the product of its value there and a fixed tangent point.
Then the derivative of an action coefficient is the coefficient with the
tangent action on the input. If the curve starts at the identity, a
functional vanishing on a tangent-stable subspace has all derivatives
zero there on that subspace. In characteristic zero, the coefficient
formula for iterated polynomial derivatives gives stability under every
scalar point of the curve. For the converse and the commutation lemma,
the identity at zero identifies the tangent action with differentiation
there. Evaluation over the infinite field determines the polynomial
coefficients, so stability under all scalar points or commutation with
all their actions passes to the tangent.
