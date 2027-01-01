# Detecting the connected regular coefficients

`PrincipalDetectionStatement` is a nonvanishing criterion derived from the
principal identity and the target part of `PrincipalRegularStatement`. Its
intended application is a singleton packet. There one only needs to distinguish
a zero Whittaker space from a nonzero one if multiplicity at most one is known.

`RegularChart.Detects` requires fixed Lie algebra tests $y_1,\ldots,y_m$ and a
real constant $C$. At arbitrarily large levels $n$ there must be a source test
$f$ of nonzero trace and a match of the form
$$
 h=\sum_i q_i B_n(y_i),\qquad |q_i|\le |D(f)| C.
$$
The source test and coefficients may depend on the level. The chart acts
before taking the linear combination. No linearity of the test realization or
of the chart is assumed. The relative bound accommodates a common rescaling
of both tests whenever such a rescaling preserves matching.

Under `Realizes` and ECR1, matched evaluations agree. `HasLimit` gives the
connected regular expansion in the limit for every fixed Lie test. Transitivity
through `AdjointTests` and linear independence of the regular distributions
make the coefficients constant. If any vanished, all the fixed target
evaluations would tend to zero. The bound on the coefficients would then force
$|T(h)|<|D(f)|$ at sufficiently large matching levels.

This criterion requires the bounded matches as input. It uses no twisted
character expansion and gives neither the size of a nonzero coefficient nor
the total multiplicity for a general packet.
