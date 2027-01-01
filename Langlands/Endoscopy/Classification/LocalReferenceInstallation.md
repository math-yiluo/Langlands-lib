# The measured atlas after packet installation

For the ordered comparisons of AGIKMS §1.6, pp. 21–22 and §5.4,
pp. 102–103, a common packet assignment must use the same matching
relations that were used for the tempered input. This module proves
internal transport results for `AubertFamily.extend`, which retains the
tempered packets and installs the prescribed packets at the new
co-tempered keys in range.

`extendAtlas` takes both lookup functions from the given atlas, using
the same keys, groups and embeddings. `extendAtlas_table` proves equality
of the resulting transfer table with the transfer table extended after
applying the original atlas. Its proof factors the table through its two
matching predicates. For each lookup, both a chart and a missing entry
give the same predicate in the two constructions. The ordered choices,
including both twists, are retained throughout.

`extendCuts` copies the parabolic cuts, Weyl data, group orbits and Levi
orbits. `extendMeasured` uses the original measured witnesses for these
cuts. The entry, class data and scale agree by definition.
`extendReference` copies both principal charts and the ambient chart.
The two alternatives for product tests, including exchange of equal
factors, are definitionally unchanged. `extendAtlas_products` then
transports product tests in row normalization by the transfer table
equality.

These results concern matching and measured data. They do not require
equality of the old and new packets away from the tempered range or
assert the existence of a geometric realization of the extended operators.
