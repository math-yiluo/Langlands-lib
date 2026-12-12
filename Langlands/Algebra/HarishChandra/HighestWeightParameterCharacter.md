# Highest-weight parameters and Weyl orbits

For a split Cartan $H$ in a finite-dimensional complex Lie algebra,
`highestWeightParameterCharacter` assigns a character of the enveloping
algebra center to each $\Lambda\in H^*$. Its normalization is the one for
which the highest weight is $\Lambda-\rho$ in the chosen positive system.

The definition comes from `harishChandraIsomorphism`. The projection used
there has the opposite convention to the highest-weight Verma ideal.
`vermaAntipodeCenter` restricts the enveloping algebra antipode to the
center, where reversing the order of multiplication preserves products.
Applying the isomorphism to this transformed element and evaluating at
$-\Lambda$ gives the desired character. In
`highestWeightParameterCharacter_eq_verma`, the projection identity at
$-\Lambda$ and the antipode identity for the Verma scalar give congruences
modulo the same ideal, since $-\Lambda+\rho=-(\Lambda-\rho)$. Uniqueness
of a scalar modulo this ideal identifies them.

`highestWeightParameterCharacter_eq_iff` uses surjectivity of the composite
isomorphism to test all reflection-invariant polynomials. By
`invariant_evaluation_eq_iff` these separate the orbits of the finite root
reflection group. Linearity removes the simultaneous sign change. Conversely,
invariance gives equality on any one orbit, including singular orbits.
