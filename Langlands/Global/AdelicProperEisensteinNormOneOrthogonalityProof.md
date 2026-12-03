# Proper-parabolic Eisenstein orthogonality on the norm-one quotient

`properEisensteinNormOneOrthogonality` proves
`ProperEisensteinNormOneOrthogonalityStatement`, the norm-one pairing in
Delorme’s (4.6). An imaginary value of a continued Eisenstein series of
square-integrable data on a proper parabolic pairs absolutely and to zero
with a split-centre-invariant square-integrable automorphic test. The pairing
uses the norm-one rational quotient Haar measure and evaluates the Eisenstein
factor at a fixed right translate by a point of the positive split centre.

The proof applies `properEisensteinNormOneOrthogonalityReduction`. It supplies
Fréchet meromorphic continuation by `eisensteinMeromorphicContinuation` and
the logarithmically weighted Levi square-integrability estimates by
`squareIntegrableInducedFormLeviSchwartz`. For the remaining premise it
applies the uniform temperedness criterion with `halfModulusRootProduct`,
`eisensteinUnitaryUniformGrowth` and `eisensteinUnitaryExponent`. This gives the
uniform Siegel bounds on compact imaginary parameter sets, including the
minimal-parabolic half-modulus factor.

In the reduction, the positive direction of the proper-parabolic modulus
gives an imaginary line on which the scalar in a monic central differential
equation varies injectively. The line has a fixed ambient split-centre
character. A unitary twist of the test matches the character and agrees with
the test on the norm-one group. The logarithmically weighted estimates and
uniform temperedness give integrability of the paired translates and
continuity of the scalar pairing. On the finite-dimensional central orbit of
the test, adjunction of the monic equation forces the scalar pairing to
vanish. A fixed split-central translate of the Eisenstein factor multiplies
the integrand by the corresponding character value.

See P. Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics 426 (2023), 109107, §4.2, (4.6), journal pp. 17–18.
