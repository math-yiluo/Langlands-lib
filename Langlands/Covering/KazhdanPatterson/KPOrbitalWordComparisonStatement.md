# Orbital comparison of Hecke words at fixed norm

`KPOrbitalWordComparisonStatement` is an internal sufficient condition for
`KPInvariantSpectralExpansionStatement`. This module proves the implication
and leaves the orbital comparison itself as a hypothesis.

Fix the number field, cover, completion identifications and nonzero finite
invariant quotient measure as in the invariant expansion. Beyond one finite
exceptional set, choose any larger finite set $V$, tame data and uniformizers
outside it, local splittings and Haar measures on it, and an orthogonal
decomposition of the discrete spectrum into irreducibles. The condition
asks for real labels on the linear indices and covering summands which
work simultaneously at every real level $t$.

* On the genuine covering subspace at that label, every smooth compact
  archimedean kernel acts by a Hilbert–Schmidt operator at every joint
  compact open level as specified in `traceLevelSmoothing`.
* Take anti-genuine finite tests on the cover, matching linear tests at $V$,
  the Haar pushforward factors there, and a smooth compact test at infinity.
  For words in outside standard Hecke generators and their conjugates, form
  the linear restricted word trace multiplied by `kpOrbitalWordScale` minus
  the covering operator trace. This difference has a single
  `KPProperWordExpansion` for all words. Its series converge for each word,
  with proper isobaric parameters on the support and a uniform bound there
  for each generator.

The condition comes from applying `KPWordTraceComparisonStatement` to
concrete traces. In `kpWordTraceComparison_of_orbital` we enlarge the
exceptional set using `exists_kpTameOutside`. We obtain the covering factors
from `exists_traceWeightFamily` and join them with the linear factors before
choosing a level or tests. At each test, `traceTest_spectrum` supplies the
covering word sums using smoothing, and `kpLinearOrbitalWeight` chooses
matches and identifies the linear weights. `CoverWordSpectrum.compare_orbital`
combines these with the assumed difference expansion. The two restrictions of
the joined family give the required trace prescriptions. Finally,
`kpInvariantSpectralExpansion_of_orbital` applies the separation result
`kpInvariantSpectralExpansion_of_wordTraceComparison`.
