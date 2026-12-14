# Spherical samples for the canonical local action

For a finite place of a number field and degree $r+1$, `normOneLocalMatrix`
inserts a local matrix as an adelic group element and applies the canonical
projection to the norm-one group. The resulting map is a group homomorphism.
The local action on the canonical automorphic $L^2$ space preserves inner
products by `inner_canonicalL2RightAction`.

Suppose a spherical vector in the smooth part of this action has eigenvalue
$c$ for one standard Hecke operator. `exists_canonicalHeckeSamples` gives
finite weighted points integrating that operator against every right spherical
scalar function. On the norm-one quotient, the sum with conjugate weights and
inverse projected points takes the pullback of the vector to its multiple by
$\overline c$.

This is a specialization of `exists_adjoint_cornerSampling` and
`adjoint_sum_of_corner_eigenvector`. Inversion preserves spherical Haar measure,
and commutativity of the spherical Hecke algebra supplies commutation with the
adjoint. Finally `canonicalNormOnePullback_inverse_sum` transports the adjoint
sum to the norm-one quotient. The argument works separately for each operator.
