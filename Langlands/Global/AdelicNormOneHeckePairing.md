# Finite sums of right translates on the norm-one rational quotient

For a connected reductive group, `normOneHaarRightInvariant` supplies right invariance of Haar measure on the norm-one subgroup. The resulting quotient measure preservation makes pullback by right translation a linear isometry on complex $L^2$. The multiplication and identity laws follow almost everywhere by composing representatives. Applying the isometry to both entries of an inner product then moves each translate to the other entry as its inverse.

For weights $w_i$ and elements $u_i$ in the norm-one subgroup, assume that
$$
\sum_i \overline{w_i} R(u_i^{-1})x=\overline c x.
$$
`inner_normOneL2RightTranslate_difference` expands this equation against $y$ and uses conjugate linearity in the first entry. It gives
$$
\left\langle x,\sum_i w_i R(u_i)y-cy\right\rangle=0.
$$
This is a conditional adjoint identity for any finite sum. Applying it to a double coset requires verifying the hypothesis for the chosen elements and weights.

If $y$ is represented by a rationally invariant function on the ambient group, `normOneRationalRestriction_mk` computes the translated function on quotient representatives. `normOneL2RightTranslate_difference_eq` combines these almost-everywhere equalities over the finite sum to identify the class of an ambient translate difference.
