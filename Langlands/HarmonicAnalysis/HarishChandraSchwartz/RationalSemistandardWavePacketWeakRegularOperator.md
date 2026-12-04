# Regular values of the compact operators

The density-free coefficient in `RationalSemistandardWavePacketWeakIntertwiningTerm`
uses the standard compact integral on its full convergence domain and a regular value
of a rational continuation at other parameters where one is available.

`compactOperatorAt_eq_continuedOperator` compares this choice to a rational presentation
that clears the integral on the full domain. On that domain the comparison is
`continuedOperator_agrees`. Off that domain a full-domain presentation restricts to
any nonempty open subset of the convergence domain, so a regular presentation exists
wherever its denominator is nonzero. The selected presentation and the full-domain
one agree on the selected presentation's nonempty open convergence region. Rational
uniqueness extends this equality to their common regular region.
`compactOperatorAt_eq_pair` uses the nonempty open starting region of another
specified continuation to compare their values wherever both are regular.

For `continuousAt_compactOperatorAt_apply`, a fixed input vector and a linear test
give a scalar polynomial numerator. The denominator is continuous and nonzero on
an open neighbourhood of the parameter. Division on that neighbourhood gives
continuity of the scalar value.

The regularizing parameter is a real power of the positive Levi modulus. Its
value at zero is the trivial character. Its continuity follows from joint
continuity of positive real powers and the compact-open topology of the
character group. Continuity of the unit and its inverse is tested in the complex
numbers. Negating the real exponent gives the inverse value.

For `continuousAt_oppositeCoefficient`, the tensor input and the dual output map
stay fixed while the first operator varies. Tensor induction reduces the
coefficient to scalar tests. On a pure tensor the test evaluates at the identity,
acts by the Levi element, and pairs with the fixed smooth functional. Addition
preserves continuity. In `tendsto_oppositeCoefficient_modulus`, the parameter
path is the product of the fixed parameter and the regularizing character. It
tends to the fixed parameter at zero, and composition gives the right limit.

`compactOppositeCoefficientAt` evaluates the two factors at the identities in
the compact models and takes the resulting Levi coefficient. The fixed compact
tensor equivalence first restricts the two inputs in `oppositeCoefficient`.
Composition of tensor maps gives `oppositeCoefficient_eq_compactValue`.
For `oppositeCoefficient_eq_scalar_mul_generic`, the scalar inverse identity
expresses the inverse reverse-dual operator as the forward dual operator divided
by its round-trip scalar. The compact comparison square and linearity of the
coefficient then identify the untwisted value with that scalar times the
generic normalized comparison coefficient.

`tendsto_oppositeCoefficient_of_generic` uses the full-domain presentations
to identify both selected operators with the specified pair values. Agreement
on the unitary generic locus identifies the generic comparison with the
unitary comparison on the same input. The right limit therefore equals the
round-trip scalar times the compact evaluation of that unitary value.

These are the regular-point operator and parameter facts used to pass from
equation (9) to equation (10) of Waldspurger VI.4.1(ii), printed pp. 312–313.
The source is `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
