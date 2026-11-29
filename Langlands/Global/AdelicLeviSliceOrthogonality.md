# Norm-one Levi tests and transport to positive slices

The pairing in Delorme’s (3.7) uses compact translates of automorphic functions on a norm-one Levi quotient. A continued full-source Bruhat term has the normalized split character in (4.3). See pp. 15–17 of [On the spectral theorem of Langlands](https://doi.org/10.1016/j.aim.2023.109107).

`ae_memLp_normOneLeviRestriction` applies the norm-one criterion for square-integrable inducing forms and Fubini to their absolute squares. For almost every element of the ambient Iwasawa compact, restriction to the norm-one Levi quotient at that right translate is square-integrable. Rational invariance and continuity give measurability of the individual restrictions.

`leviSliceOrthogonality` starts with absolute convergence on the identity slice and zero of its inner Levi integrals for almost every compact translate. Fubini gives zero of the identity slice pairing. A normalized split-character eigenfunction transforms on the positive slices by the character times the half modulus, and a square-integrable inducing test transforms by the half modulus. The integrand on each slice is therefore a constant multiple of the integrand on the identity slice. Integrability and zero follow on every positive slice.

`continuedBruhatOrthogonal_of_identityLeviPairings` applies this result to a meromorphic continuation agreeing with an actual full-source Bruhat term in the regular chamber. Meromorphic continuation supplies the normalized split character from the Bruhat term. The identity-slice integrability and the vanishing of its fibre integrals are the inputs to this implication.
