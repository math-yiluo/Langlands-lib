# Localizing a full-group test

`FullLocalizationStatement` relates two local models of the operator and
the ordered endoscopic product used in a simultaneous comparison. The
source is the full group of a `TablePlace`. The test is supported on the
component of the word, which may be the component outside the identity
subgroup. For a tempered presentation the Arthur element is zero, so
this is also the shifted component in `Operators.ALIR`.

`FullSourceAt` gives a topological group identification carrying the
source Haar measure to the table Haar measure. It allows the test
$(f+f\circ\sigma^{-1})/2$ in these coordinates, where $\sigma$ is a
measure preserving inner automorphism. Taking $\sigma$ to be the
identity includes the case of no averaging. The inclusions and
projections for the residual occurrences resolve the identity. Group
actions respect the inclusions, and the diagonal blocks of the
localized operator are the paired self-maps times $[G:G^\circ]^{-1}$.
The source model integrates its action against all algebraic linear
functionals.

The conclusion gives a local test with this evaluation and the
operator value of the original $f$. There is a further conclusion
conditional on `FullTargetAt`. This requires transport of the weighted
source orbits to reference orbits invariant under $\sigma^{-1}$,
matching on those orbits before averaging, and realization of the
smooth ordered target product with its table distribution. For each
matching ordered pair, there is a local target test matching the same
localized source, with the ordered endoscopic value.

This is a full-group version of the trace and test transports in
`TableTraceStatement` and `OrderedTests`. The component and index
conventions come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, pp. 22–23 and 181–182. Remark D.2.2
concerns connected tests. The full-group transport assumptions here
must be supplied separately.
