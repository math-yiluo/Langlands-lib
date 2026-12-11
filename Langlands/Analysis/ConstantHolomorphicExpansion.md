# Finite exponential-polynomial expansions of constant systems

`coordinateExponentialMonomial μ d x` is the exponential of
`∑ i, μ i * x i` times the monomial `∏ i, x i ^ d i`.
`exists_expPolynomial_of_mem_constantHolomorphicSystemSolutions` expresses any
entire solution of a finite-dimensional constant system as a finite linear
combination of these scalar functions with vector coefficients.

The proof starts at the origin and adds one coordinate at a time. In the new
coordinate the evolution is linear on the previous vector coefficients.
The generalized eigenspace formula expands each new coefficient into finitely
many terms, each with a weight and degree in the new coordinate. The proof
indexes the resulting finite sum by the previous term, the new weight and the
new degree. This argument uses the evolution identities on the given solution
and requires no commutation hypothesis on the coefficient operators.
