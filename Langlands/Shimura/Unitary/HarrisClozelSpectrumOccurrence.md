# Local occurrences in the selected summand

`TraceSpectrum.subrep` realizes a summand of a trace spectrum as a subrepresentation of the canonical right action. `closedIrreducible` proves that this subrepresentation is closed and irreducible. `localEmbedding` embeds its finite local factors equivariantly and injectively into the restriction to the corresponding local group.

`HasFiniteDescent` expresses the finite-place conclusion of `ClozelUnitaryDescentSupercuspidalStatement` for a given family of local realizations and a fixed unitary subrepresentation. Each compact open level has its own finite exceptional set of primes. At each remaining unramified prime and for each compatible chart, there must be an irreducible admissible local representation occurring in the subrepresentation and satisfying unramified base change.

## Origin

The construction takes the invariant subspace of the Hilbert sum with its given action. The local embedding uses `SummandFactorization.embedding` and `exists_localIntertwiningMap_of_range_le`. In `TraceSpectrum.hasFiniteDescent` the hypothesis is the cofinite base change property on trace charts supplied in `TraceChartMaps.exists_baseChange`. The finite exceptional set of places is enlarged by the image of the finite set of failures in its complement. `exists_finset_of_eventually_traceChart` then gives the requisite primes for each compact open level. The same local factors with their embeddings witness the conclusion.
