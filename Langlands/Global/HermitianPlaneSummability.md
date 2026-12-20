# Absolute summability for row Schwartz–Bruhat tests

`summable_planePhaseIntegral` treats the orthogonal sum of a nonempty finite
diagonal block and a hyperbolic plane. Assume a finite-dimensional simple
rational algebra in which every nonzero element is invertible, an involution
of the second kind, and symmetric unit coefficients in the diagonal block.
If $f$ is Schwartz–Bruhat in the row coordinates of a rational basis $e$,
then both $f$ and its Fourier transform have absolutely summable
`planePhaseIntegral` coefficients on the symmetric rational units.

The argument supplies the overlap bounds of `HermitianPlaneDecay`. First
consider a function dominated in row coordinates in the sense of
`IsRowDominated`. Multiplication by one nonzero denominator puts the finite
coordinates of the support inside the integral box. The inverse scaling and
`finitePlaneRow` give a compact bound on the finite component. Take the
union of all its coordinate images. By `exists_compact_open_frame_subgroup`
this union is contained in one compact open additive subgroup $U$. On the
real side, the operator norm of the inverse of `archPlaneRow` transfers the
row decay bound to the original norm. For an integrable function these
bounds imply `HasOverlapBound` by `hasOverlapBound_of_decay`.

Apply this construction to the test in basis $e$ and to the Fourier transform
in `planeDualBasis`, using `planeFourier_isPlaneRowTest`. Both integrals use
`planeHaar e`. Taking the sum of the two compact subgroups and the larger
of the two constants gives common bounds. Thus
`summable_planePhaseIntegral_of_overlap` gives summability for $f$.
Finally `planePhaseIntegral_fourier` applies `integral_phaseFourier_inversePhase`
to identify the transformed coefficient at $-t^{-1}$ with the original
coefficient at $t$. Reindexing proves the second summability assertion.
