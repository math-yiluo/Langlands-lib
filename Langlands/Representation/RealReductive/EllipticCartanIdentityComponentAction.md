# Weyl transport from the compact Cartan of the identity component

The inclusion of the compact Cartan normalizer of \(({}^0G)^0\) into the
normalizer of the original Cartan induces `cartanIdentityComponentWeylEquiv`.
The image is the subgroup of the original Weyl group whose elements have a
representative in \(({}^0G)^0\). The equivalence is the composition of
`identityComponentCompactWeylEquiv` and
`compactCartanWeylGroupEquivIdentityComponent`.

The Lie algebra inclusion of the compact Cartan commutes with the adjoint
action of each normalizer representative, including its inverse. Restriction
of a form therefore commutes with precomposition by the inverse adjoint
action. The two determinants agree because the Cartan equivalence conjugates
the restricted operators before and after passage to the identity component.
The split central summand of the original Cartan contributes a factor of one,
as in `det_adjoint_restrict_eq_zeroReductive`.
