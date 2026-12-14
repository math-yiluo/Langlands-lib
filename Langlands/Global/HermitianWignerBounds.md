# Wigner estimates for Hermitian frame tests

`IsFrameWignerTest` requires a continuous complex function on adelic triples,
a bound by a Schwartz magnitude on a finite lattice box, and joint Wigner
decay for the singleton family. The pairing is the symmetric polar trace
pairing with the split character. The Haar measure is `frameHaar`.

## Finite support and majorants

`exists_frameBox_cover` uses density of the rational triples, proved in basis
coordinates by `denseRange_finiteAdeles_algebraMap`. Translates of any full
lattice box by rational triples cover a given compact set. Enlarge the
lattice by the coordinates of the finitely many translations in a subcover.
The resulting lattice works in all three factors.

Consequently `hasTestDecay_iff_frameBox` identifies uniform test decay with
a single box and Schwartz bound. One direction uses `HasSplitDecay.majorant`,
the other the polynomial bounds on a Schwartz map. The magnitude of a box
test is integrable by `isFrameRowTest_of_box`, giving `frameHaar_hasSplitMajorants`.

## Fourier stability

For a simple algebra and an invertible rational level, `isFrameWignerTest_box`
follows from `isFrameFourierBox`, `frameFourier_inversion` and the two
reflected overlap estimates combined in `HasTestDecay.wigner`.

Conversely `HasWignerDecay.frame_transform` applies the marginal estimate
to families of row tests, using multiplication by the rational half on the
finite coordinates. This proves a box bound on the transform without assuming
its integrability. Both tests then satisfy the row conditions, so inversion
applies. `IsFrameWignerTest.fourier` transports joint decay through the signed
exchange of position and frequency in `phaseWigner_fourier`. These are derived
estimates for the Fourier generator of the Hermitian frame test orbit.
