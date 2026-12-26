# Proof of the comparison from marked standard character rows

`heckeComparisonRows` proves `HeckeComparisonRowsStatement`. Its inputs
are the individual results and models listed there.

At each place choose an inverse transition for the supplied composition
series. Use its descent and the local character result to obtain a leading
coefficient proof, a formula and finite classes. The auxiliary predicate
`Presented` expresses the desired conclusion for a pair of rows and a
marking of their occurrences. Rewriting this pair by the defining equality
of `FromStandards` transports the entire presentation at once. The orbit
equivalence of the descent presentation is the identity, so the marking
agrees with triviality by definition.

The block evaluations give the restricted formulas. The level equality
and the two inclusions supply vanishing away from the selected data by
admissibility. The orbital product result now gives the global factors.
To commute transfer with restriction, take a local matching test. Rewrite
both transfers as stable evaluations and apply stable compatibility.

The tensor model provides the compact coordinates directly and yields
the two spectral product properties by the ramified character result.
Choose the local presentations simultaneously and use the cuspidal charts
for separation at every place. This gives the comparison and retains the
assertion about each marked occurrence.
