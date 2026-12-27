# Common smooth cuts and convergence for a finite sum of adelic Levi terms

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, p. 1226, cut functions by height. The Levi test of X.7.2,
p. 1228, is a finite sum. `CutSum.Statement` allows the individual terms
to have different systems of smooth cuts when combining the estimates of
X.7.3, pp. 1231–1233.

Fix a twisted adelic discrete model on the Levi with counted spectra for
the main term and the proper terms. Assume `AdelicCuts.Statement` and
`HeightFibre.Statement`. Given a finite family of `LeviPeak.Cut` with
smooth height cutoffs, the statement constructs smooth cuts for their
pointwise sum. The test at each height inherits the condition of being
the unit outside the given level whenever all input tests there have it.
For each spectral label the normalized coefficient at a height is the
sum of the corresponding coefficients of the terms. The empty family is
allowed.

Suppose also that each system has continuous integrable height functions
and satisfies `LeviPeak.Absolute` at the given level. The sum has these
properties, and its frequencies are the sums of the individual Fourier
transforms. At every height Fourier inversion recovers the normalized
coefficient. Its absolute value is bounded by the integral of the norm
of the corresponding Fourier transform. These bounds are summable over
the labels independently of the height.
