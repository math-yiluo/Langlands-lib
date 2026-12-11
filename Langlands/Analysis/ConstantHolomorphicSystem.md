# Coordinate evolution and its exponential-polynomial expansion

`constantSystemEvolution B t` is the exponential of the continuous operator
`t • B`. For a constant system on all of complex coordinate space,
`eq_constantSystemEvolution_of_mem_holomorphicSystemSolutions` expresses the
solution after displacement in one coordinate in terms of its initial value.

The chain rule restricts the system to the scalar parameter of the coordinate
line. The product rule and the derivative of the operator exponential show that
applying the evolution at time `-t` to the restricted solution gives a
function with zero derivative. Its constant value is the initial value.
Multiplication by the evolution at time `t` recovers the solution.

For finite-dimensional `E`, `exists_expPolynomial_constantSystemEvolution`
decomposes an initial vector into components in maximal generalized
eigenspaces. On the component with eigenvalue `μ`, the evolution factors into
the scalar exponential of `μ * t` and the exponential of the shifted operator.
A power of the shifted operator kills the component, so the exponential
series on that component is a finite polynomial.
