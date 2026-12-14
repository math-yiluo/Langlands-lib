# Height-weighted cancellation for compact-finite sections

`kpIntertwiningDivisorPairingKFinite` derives the pairing for sections finite
under right translation by the preimage of the standard archimedean compact
subgroup. The two continuation
domains may differ. At a point of the active root divisor in the strip,
take analytic germs agreeing with the respective coefficients locally on
those domains. The sum of their values, weighted by the Iwasawa heights for
`w` and `w * Equiv.swap i j`, vanishes.

## Proof

The proof uses existence of normalized families twice.
`kpNormalizedIntertwiningExistence` supplies existence and
`kpNormalizedIntertwiningCoefficientReduction` gives the holomorphic
normalized coefficients for each continuation. For the identity on the
divisor, `kpNormalizedIntertwiningDivisorStatement_of_inputs` combines
`kpNormalizedIntertwiningSimpleDivisor` with `kpNormalizedIntertwiningCocycle`.
Conjugation moves
the given root to a simple root near the center of the strip, and the
identity theorem extends the equality along the divisor.
`kpNormalizedCoefficientDivisorStatement_of_operators` carries this equality
back to the height-weighted normalized coefficients by uniqueness.

`kpIntertwiningDivisorPairingStatement_of_inputs` applies these two results
and `Langlands.Global.heckeCompletedLFunctionPoles_proof`. The scalar
normalizing ratios for the other roots cancel on the regular part of the
divisor. At the active root the two simple poles with opposite local
parameters give the sign `−1`. The reduction passes to the analytic germs by
continuity, so it also covers intersections where individual ratios may be
singular. See `KPIntertwiningDivisorPairingReduction` for the argument with
the completed Hecke L-functions.

The resulting pairing applies to every inducing section in
`kpEisensteinSections`. For the compact-finite assertion the proof takes
the first component of the section membership and leaves all remaining
arguments unchanged. This restriction does not feed an operator output
into any hypothesis requiring compact finiteness.
