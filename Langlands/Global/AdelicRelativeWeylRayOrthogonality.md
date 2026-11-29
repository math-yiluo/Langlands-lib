# Weak pairing on relative slices from regularized Weyl ray tests

`exists_nonzero_characteristicDirection` gives a direction in the relative
coroot space with strictly positive simple-root evaluations when the
standard index is proper. Characteristic truncation supplies a direction
with positive evaluations. A proper standard index implies that the set of
ambient simple roots is nonempty, and a positive evaluation excludes the
zero vector.

`HasNormalizedWeylRayPairing` is a finite presentation for the regularized
pairings on the ray \(T=kv\). The presentation includes the Levi retractions,
Weyl conjugations, matching of simple-root sets by inverse Weyl classes,
and eventual equality of the holomorphic representatives with the finite
regularized orthant sum on a dense subset of the full imaginary axis. The
retained labels at the inducing parabolic with identity Weyl class have the
same constant weight on the imaginary axis. Their spatial sum at a
coroot-coordinate slice is that weight times the normalized Levi pairing.
The slice integrability is part of the presentation.

`relativeWeylRayOrthogonality` proves `RelativeWeylRayOrthogonalityStatement`.
The identity Weyl Fourier theorem supplies relative spectral coordinates
and the common positive spectral Haar factor. With those coordinates and
`coordinateSpectralMeasure`, a zero limit for every smooth compact relative
test gives zero for the spatial sum by `weylIdentitySpatialVanishing`.
Cancelling the positive volume factor and the half-modulus normalization
sets the unnormalized Levi integral to zero. The supplied absolute
convergence holds for the same integrand.

This combines the identity term of the ray limit in the proof of Lemma 7.11
with its use at the end of Theorem 7.9 in Patrick Delorme, *On the spectral
theorem of Langlands*, Advances in Mathematics 426 (2023), 109107, p. 35.
The regularized pairing and its Fourier description occur in (7.9)–(7.12),
p. 25, and Proposition 7.8, p. 33. The PDF in
`delorme-2023-spectral-theorem-langlands` has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
