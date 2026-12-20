# Wigner transforms on the extended Hermitian space

`IsPlaneWignerTest` requires `IsPlaneRowTest` and joint rapid decay of
the Wigner transform in the sense of `HasWignerDecay`. The latter includes
compact support in the finite phase coordinates. This choice adapts
`IsFrameWignerTest` to a finite diagonal block with a hyperbolic plane.

`HasTestDecay.planeBox` obtains a common Schwartz majorant for a family
with uniform decay. The finite coordinates of its support lie in a compact
open additive subgroup obtained by bounding all coefficients at once.
For a continuous test, the majorant gives `IsPlaneRowTest` by the pure
Schwartz–Bruhat bounds. Conversely, `hasTestDecay_of_planeRow` uses
`exists_plane_finite_support` and `exists_plane_real_bound` to recover
rapid decay from row domination. A single compact open cutoff also supplies
the integrable majorant in `planeHaar_hasSplitMajorants`.

`IsPlaneWignerTest.transform` applies `HasWignerDecay.transform` to obtain
row bounds for the Fourier transform. Continuity follows by dominated
convergence. For a simple coefficient algebra with symmetric unit diagonal
coefficients, `planeFourier_inversion` now applies. The identity
`phaseWigner_fourier` exchanges the two phase variables up to a sign and
a unit scalar. This proves Fourier stability in `IsPlaneWignerTest.fourier`.
For a family of such tests, `HasWignerDecay.plane_original` uses inversion
to pass from uniform Wigner bounds back to uniform test bounds.

Finally `isPlaneWignerTest_of_schwartzBruhat` starts with a row
Schwartz–Bruhat test. Its transform has row bounds in the polar dual basis
by `planeFourier_isPlaneRowTest`. Decay in the original coordinates follows
for both functions, so `HasTestDecay.wigner` gives the required joint decay.
