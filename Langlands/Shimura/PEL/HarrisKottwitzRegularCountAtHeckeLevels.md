# The regular point count at the selected Harris Hecke levels

`weighted_tameHeckePointCount_eq_regularTripleSum` specializes the regular
Harris point-count statement to the chosen integral model at the base tame
level and to the models at its Hecke intersections. The test uses the
conjugated reflex embedding and the corresponding count exponent.

The proof applies `HarrisKottwitzRegularPointCountStatement` with the
single-place coefficient system `cmHarrisPointCountLambdaCoefficients` and
the transporter coefficients `cmHarrisPointCountHeckeCoefficients`.
The fixed-point traces at the two represented legs are definitionally
the normalized counts `cmHarrisTameHeckePointCount`, including the division
by the coefficient transport scalar. Reindexing the sum over the subtype
of the support gives a sum over the support itself. The conclusion retains
the finite support of the triple terms and their coefficient
\(\lvert\ker^1(\mathbb Q,G)\rvert\).

The regular point-count input is the covolume form of Kottwitz's count
in *Points on some Shimura varieties over finite fields*, Journal of the
American Mathematical Society **5** (1992), formula (19.5), p. 442.
