# Simultaneous local choices in character separation

A choice at each place may enter both families of local characters. The
coefficients of the two trace sums stay fixed. Suppose the bounds, conjugation,
moment comparisons and isolation in `exists_matching_summand` hold for every
family of choices, with the same distinguished index on the first side.
Suppose also that matching the distinguished characters at every place for a
family implies a local conclusion $R$ at every chosen value for the nonzero
second summand. Given a default family, `exists_matching_summand_cofinite`
produces one nonzero second summand for which $R$ holds for **every** local
choice at all but finitely many places.

## Origin and proof

The quantifiers arise when the local comparison uses a chart and the desired
conclusion is uniform in charts. `exceptionalSummands` consists of the indices
with nonzero coefficient at which some choice violates $R$ at infinitely many
places. The comparison on empty support gives summability of the second
coefficients, so this set is countable.

`exists_detecting_family` uses the default family if the set is empty.
Otherwise enumerate the set by the natural numbers, allowing repetitions. At
each step choose a place with a failure for the corresponding index, avoiding
the finitely many previously chosen places. Select a failing local choice
there and use the default elsewhere. Apply `exists_matching_summand` to this
family. Its nonzero matching summand satisfies $R$ at every selected value,
so it cannot be one of the enumerated indices.
