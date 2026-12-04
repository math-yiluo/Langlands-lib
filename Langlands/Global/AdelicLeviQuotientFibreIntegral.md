# Integration along norm-one Levi fibres

The theorem `PositiveRealTorus.integral_prod_rationalQuotient_eq_of_fibres`
compares integrable functions on the full rational Levi quotient, with an
additional measured parameter space. Equality of their integrals on each
norm-one rational quotient fibre implies equality of their full integrals.
This is the Fubini step that permits the norm-one Levi projection identity
to be used in the mixed truncation pairing in Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series*, §5.2, p.320.

The proof transports both functions through
`measurePreserving_rationalQuotientDecomposition`. It places the Haar
normalization factor in the measure of the positive split centre and uses
left invariance to evaluate the functions on representatives given by a
positive point times a norm-one point. Fubini then applies the fibre equality
at every positive point and every value of the additional parameter.
