# Functional calculus in the image of a real matrix representation

`Langlands.Algebra.exists_map_eq_cfc` applies to an algebra homomorphism
$\rho$ into square real matrices and an element $a$ with self-adjoint
image. For any real function $f$, it gives an algebra element whose image
is the matrix functional calculus $f(\rho(a))$.

Lean uses `Matrix.finite_real_spectrum` to obtain the finite interpolation
set and `Lagrange.interpolate` to find a polynomial agreeing with $f$ on
it. The preimage is that polynomial evaluated at $a$. Algebra
homomorphisms preserve polynomial evaluation, and `cfc_polynomial` and
`cfc_congr` identify the resulting matrix with the functional calculus
of $f$.
