# Height-weighted cancellation on root divisors

`kpIntertwiningDivisorPairing` proves `KPIntertwiningDivisorPairingStatement`
for all inducing sections in `kpEisensteinSections`. At an active positive-root
divisor in the strip, the analytic representatives for `w` and `w * Equiv.swap i j`
have opposite values after weighting by their respective Iwasawa heights.
The representatives need only agree locally with the coefficients on their
respective continuation domains.

## Proof

`kpNormalizedIntertwiningExistence` supplies a normalized operator family.
`kpNormalizedIntertwiningCoefficientReduction` uses this existence result to
obtain holomorphic normalized coefficients. To compare the two coefficients
on the divisor, `kpNormalizedIntertwiningDivisorStatement_of_inputs` combines
`kpNormalizedIntertwiningSimpleDivisor` and `kpNormalizedIntertwiningCocycle`.
Conjugation reduces a general positive root to a simple one near the center,
and analytic continuation extends the operator identity along the divisor.
`kpNormalizedCoefficientDivisorStatement_of_operators` uses existence again
to transfer the identity to the height-weighted normalized coefficients.

Finally `kpIntertwiningDivisorPairingStatement_of_inputs` applies
`Langlands.Global.heckeCompletedLFunctionPoles_proof` and the two coefficient
results. The ratios for the other roots cancel at generic points of the
divisor. The two simple poles at the active root have opposite local
parameters, so their ratio tends to `−1`. Continuity of the analytic
representatives gives cancellation also at intersections of divisors.
