# Comparing traces with regular elliptic rational powers

`KPTraceCoverData.powerOperatorComparison` proves `PowerOperatorComparison`
for positive rank with the stated adelic topology hypotheses. The linear
Haar measure is the pushforward of the covering Haar measure. Take two
central tests whose cutoff averages define trace-class operators with given
traces. Assume the covering input is anti-genuine, the two full central
averages form a `kpTraceFactoredPair`, and their factors satisfy the finite
and infinite matching conditions. Suppose every rational orbit meeting the
linear input up to central translation has regular elliptic $n$-th power and
every rational orbit meeting the covering input up to central translation is
regular elliptic. Then the two given operator traces are equal.

`RealizesTensor.comparePower` applies this to restricted tensors with the
measures and characters of `RealizesTensor`. It assumes the tame unit
transfer, prescribed scaled units off the selected set, local tests on that
set, matching there at finite places and the infinite matching identity.
The rational support hypotheses are on the two adelic tests before central
averaging. The result is conditional on the operator traces of the two
cutoff averages and on the specified normalization of measures.

## Proof

This is a variant of the finite expansion argument in `KPTraceOperatorComparison`
and `KPTraceMatchedTests`. Apply `kpTracePowerSupport.cut` to obtain the
regular elliptic rational supports used by `kpTraceCentralTrace.expansion`.
The geometric hypotheses follow from compactness of the regular elliptic
centralizer quotient and closedness of the orbits, using the split-centre
quotient on the covering side. In `kpTrace_finite_comparison` use the
rational good-element criterion and the formula for rational central scalars.
The orbital integral of the full linear average on every exceptional orbit
is zero by `kpTracePowerSupport.orbital_zero`. The remaining orbit identity
is `kpTrace_star_orbit_comparison` for the given factors.

For the tensor version, `TameOutside.assemble` produces the tensor factors,
and `RealizesTensor` gives continuity, compact support, anti-genuineness and
factorization of the averages. Use the selected cutoffs with the two rational
central characters. At finite places outside the selected set, `scaledUnitMatch`
provides the matching of the central averages of the scaled units.
