# Cartesian restriction of the arithmetic Fourier transform

`Langlands.Henniart.Laumon.arithmeticFourierTraitRestriction` proves
[`ArithmeticFourierTraitRestrictionStatement`](FourierTraitRestriction.md). The two charts
correspond to Laumon (1987), (2.3.2.1)(iii), p. 160, and (2.3.3.1)(iii), p. 161. The nearby-cycle
comparison uses specialization on the strict target, as in SGA 7 XIII, (2.1.2.3) and (2.1.7.1).

At a finite target and at infinity, the pointed strict-localization results of
`FourierStrictTargetLocalization` identify the strict trait over the arithmetic target and
preserve the chosen geometric closed point. `FourierTraitRestrictionIsomorphisms` uses that
identification to apply weakly étale base change to the Cartesian square. It proves invertibility
of both trait restriction maps and the geometric generic restriction map at infinity.

`FourierStrictExchangeCoherence` supplies Galois equivariance of the base change map, Galois
equivariance of specialization and compatibility with change of coefficients. Its naturality
of specialization applies directly to each of the two trait restriction maps. At infinity,
`FourierGenericRestrictionEquivariance` gives the descent equation for the geometric generic
comparison with the affine transform.
