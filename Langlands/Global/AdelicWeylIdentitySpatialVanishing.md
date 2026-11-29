# Vanishing of the spatial polynomial from the tested Weyl limit

`weylIdentitySpatialVanishing` proves `WeylIdentitySpatialVanishingStatement`.
Suppose that the tested regularized pairings have the finite-germ Fourier
limit of `HasIdentityFourierEvaluation`, with positive spectral Haar factor,
and that the same integrals tend to zero for every smooth compact test.
Then the identity-Weyl spatial sum is zero at every real coroot coordinate.

For a fixed spatial coordinate, multiply its negative Fourier phase by a
smooth bump equal to one on a ball containing the finite set of spectral
points. The resulting compact test has the same germ as the phase at each
point of that set. Uniqueness of limits and the nonzero Haar factor give zero
for the germ functional on the compact test. Germ locality gives zero on the
phase, and its Fourier evaluation is the spatial sum.

`relativeSlicePairing_eq_zero_of_identityWeylSpatialSum` applies this vanishing
when the spatial sum is a positive scalar multiple of the normalized Levi
pairing at a given split-component point. The half-modulus in the normalization
is an exponential and is nonzero. Cancelling the scalar and the normalization
gives zero for the slice integral, together with its supplied integrability.

The argument formalizes the final use of the distribution formula after
Lemma 7.11 in Patrick Delorme, *On the spectral theorem of Langlands*,
Advances in Mathematics 426 (2023), 109107, p. 35. The normalized pairing is
Delorme's (3.7), p. 15. The Fourier evaluation and identification of the
spatial sum with the pairing are inputs. The PDF in the registered source
`delorme-2023-spectral-theorem-langlands` has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
