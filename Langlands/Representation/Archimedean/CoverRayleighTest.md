# Weak translates of the compact Frobenius test

For a minimal parabolic and a Jacquet eigenquotient, `rayleighTest` sends a
compact-finite vector to the Haar square class of its compact Frobenius function.
`rayleighNormal` applies the compact-finite adjoint to the Frobenius embedding.
The adjoint identity and the integral formula for the inner product in $L^2$
give `inner_rayleighNormal`, identifying the induced form with the test pairing.

For inner type, fix a lift $g$ of a group element. At parameter zero, the
compact norm is invariant under translation by the Hermitian pairing formula
`coverCompactHermitianPairing_translate`, since zero is its own dual exponent.
At parameter $\xi$ the translated restriction differs from the one at zero by
multiplication by $\exp(-\xi(H(g^{-1}k)))$. This function of $k$ is continuous
on the compact group and hence bounded. `exists_norm_rayleighTest_translate_le`
uses this comparison to bound the translated squared norm by a constant depending
on the parameter and translate times the original squared norm.

For `hasWeakRayleighTranslates_test` take the normalized exponent of the
eigenquotient. The translated adjoint identity
`integral_inner_frobeniusSectionAt_translate` supplies the pairing required by
`hasWeakRayleighTranslates_of_pairing`. This yields weak translates for every
adapted basis without requiring the translated vector to be compact-finite.
