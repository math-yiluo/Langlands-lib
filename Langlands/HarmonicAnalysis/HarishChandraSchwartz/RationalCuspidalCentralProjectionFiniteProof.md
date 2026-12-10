# Finiteness of the actual cuspidal central image

`rationalCuspidalCentralProjectionFinite` proves
`RationalCuspidalCentralProjectionFiniteStatement` at arbitrary universe `u`.
For every compact open `H`, the carrier of `rationalCuspidalCentralLevelSpan`
equals `rationalCuspidalCentralLevelImage`, and the span is finite dimensional
over `ℂ`. The image is formed by integrating the `H`-bi-invariant cuspidal
rational Schwartz functions against the inverse unitary character using the
given Haar measure on the point-image of the split component. The theorem
includes local fields of positive characteristic and groups of relative
semisimple rank zero.

The proof applies `rationalSourceSynthesisReduction` with both the field and the
section universe set to `u`. It supplies the four source wave-packet inputs from
`rationalSourceComponentContinuity`, `rationalSourceProperPacketIntegrability`,
`rationalSourceSynthesisInverse`, and `rationalSourceProperOrbitSymmetry`.
The reduction uses the published induction on relative semisimple rank.
It constructs the degree-zero operator at each special-vertex compact with a
closed height integral there, using orbit finiteness and source Fourier
injectivity only in strictly smaller rank.

The proof takes the degree-zero operator existence conclusion of that reduction
and applies `rationalSourceDegreeZeroCentralFiniteReduction`. For the given
maximal split torus and generic cocharacter, this theorem chooses a
special-vertex compact and a conjugate closed matrix representation integral
there. The degree-zero operator gives the finite-dimensional image via the
VIII.4.1 reproducing kernel. The reduction transports both conclusions to the
original compact and closed representation, keeping the central Haar measure,
unitary character and level fixed.

The source is [Waldspurger (2003), Théorème VII.2.5 and Proposition VIII.4.1,
printed p. 320 and pp. 327–330](https://doi.org/10.1017/S1474748003000082).
