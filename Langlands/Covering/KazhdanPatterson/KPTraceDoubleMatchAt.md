# Local matching conditions in degree two

`KPTraceCoverData.ArchPowerCharacters` records the continuous central
characters at an infinite place, the prescribed character on the covering
kernel, and agreement between the scalar and its corrected square lift.
`archPowerCharacters_of_global` derives these conditions from the compatible
global characters and the prescribed place restrictions. The split centre of
the linear source supplies triviality on the positive real ideles, so the
restrictions coincide with the continuous characters used for averaging.
Agreement on scalars uses `PlaceCharacters.infiniteScalarLift`.

`DoubleMatchAt` combines `ArchCoverPowersAt` with local orbital matching of
the central averages at every index $2k+1$. The root is a rational matrix
whose square is regular elliptic. The test on the linear group is
`doubleLinearPower`, and the lift in the comparison uses `kpTraceArchStarSign`
computed from any complex diagonalization in the chosen embedding.

`exists_doubleMatchAt_complex` proves existence of such a family at a complex
place, with arbitrary Haar measures, even when the number field has real
places as well. Here the spectral sign is one. The corrected scalar lift is
the square of the section value by `complex_scalarPower` and injectivity of
the local embedding. Thus the local characters satisfy the hypothesis of
`IsCentreMeasurePair.powers_match`. Choose the compatible measure on the
covered centre and multiply the cover powers by one positive constant to
recover the same averages with the prescribed measure. This rescaling
preserves all the required cover conditions.
