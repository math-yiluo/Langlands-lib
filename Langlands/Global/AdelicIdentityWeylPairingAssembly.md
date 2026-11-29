# Normalized Levi pairings for the retained Weyl labels

`exists_identityWeylPairingPolynomial` takes a unitary exponent component
with integrable pairings against a split-equivariant inducing form. The
normalized coroot polynomial theorem gives a polynomial valid for all
height twists of the inducing form. At twist zero the height factor is one,
and the exponent in the pairing is the negative of the component exponent.
For parabolics equal to the inducing parabolic, the reindexing of the coroot
coordinates gives the corresponding `identityWeylSpatialTerm` with weight one.

`identityWeylNormalizedPairing` proves `IdentityWeylNormalizedPairingStatement`.
It assumes that the tested function is the sum of the components indexed by
the retained labels. These are the labels at the inducing parabolic with
identity Weyl class. The hypotheses match each retained polynomial with the
normalized pairing against its component and give the same weight for all
such labels. The Levi integrand is additive in the second argument, including
its complex conjugation. Finite summation preserves integrability and commutes
with the integral. This identifies the weighted spatial sum with the common
weight times the normalized pairing against the sum of the components on
each coroot-coordinate slice.

This is the finite summation in Delorme's use of Lemma 7.11 at the end of
Theorem 7.9, with the normalized pairing of (3.7). The polynomial formula for
an individual twist is the specialization at zero of the expression in
(7.12). The inputs describe the matching of the retained labels and their
polynomials to the unitary components. In the application the common weight
comes from the Haar normalization of the inducing parabolic.

Source is Patrick Delorme, *On the spectral theorem of Langlands*, Advances
in Mathematics 426 (2023), 109107, pp. 15, 25, and 35, registered as
`delorme-2023-spectral-theorem-langlands`. The PDF has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
