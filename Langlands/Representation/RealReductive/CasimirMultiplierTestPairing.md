# The test multiplier paired with a local eigenfunction

Let the initial bi-\(K\)-finite test be supported in the Cartan tube of
radius \(r\). If a smooth test \(q\) satisfies
\(\Omega q=\bar z q\) on the tube of radius \(r+\alpha.\mathrm{radius}+1\),
then integrating the test multiplier against \(\bar q\) multiplies the
original pairing by \(\alpha.\mathrm{transform}(z)\).

The proof applies `CartanWaveCompactPairing` with conjugated time profile.
Conjugating the profile and spectral parameter conjugates the transform.
Indeed, the two possible square roots differ at most by sign, and the even
scalar wave is unchanged by that sign. Taking the adjoint places the wave
average on the initial test with its original profile. The finite compact
Casimir expansion from `CompactCasimirTestSpectrum` keeps all components
in the initial tube, so the same local equation applies to each summand.
