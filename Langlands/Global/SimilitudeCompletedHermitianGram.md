# Integral Hermitian forms in completed coordinates

Transporting the local involution through the completed matrix chart produces
an anti-equivalence with the extended centre involution on scalars.

`exists_completedHermitianGram` assumes a completed matrix chart in positive
degree, preservation of its integral order by the involution, and a coefficient
whose difference from its conjugate is a unit. It gives a nonsingular Hermitian
form over the completed integral tensor. Its Gram matrix after scalar extension
induces the given involution on the full generic matrix algebra.

The argument is derived from the product descriptions `IntegralTensor.tensorEquiv`
and `IntegralTensor.genericFiberEquiv`. Composing the anti-equivalence with the
coefficient adjoint gives a coefficient-linear automorphism preserving integral
matrices. `exists_integral_conj_of_product_chart` transports it to the product
of fields and applies `exists_integral_unit_conj_of_algEquiv_pi`. Compatibility
of the two tensor descriptions identifies the resulting conjugator with a unit
over the integral tensor.

The resulting adjoint formula restricts to an involution on integral matrices
by injectivity of the coefficient inclusion. The product of local rings admits
Artin units by `exists_isUnit_add_mul_map_of_productLocal`, so
`exists_hermitian_form_of_involutive_conjugate_adjoint` gives the integral
Hermitian form. The two conjugations agree on all matrix units and hence on
every generic matrix by linearity.
