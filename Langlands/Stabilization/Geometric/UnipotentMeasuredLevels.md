# Measured series at the enlarged levels

This construction applies the ordinary unipotent expansion of J. Arthur,
*A measure on the unipotent variety*, Theorem 8.1, p. 1269 and p. 1273,
in the comparison of *A stable trace formula I. General expansions*, §2,
pp. 26–34. It relates the rational class measures used in the change of
places to the central projection (2.6) in one resolved coefficient system.

For each member of the system at the original set $V$, `Original` keeps
its Levi data, their order and the radical measures of the Levi lifts.
The lifts come from `RawFamilies.series` at those cases. For each allowed
enlargement $S$, `Added` uses the full and proper product bases and the
stable weights on the proper Levis. The ordinary integral data are on the
pairs of series selected from the same raw families. Their relative scales
are specified for each enlarged rational label.

`Added.enlargement` gets the projections from `RawFamilies.projections`
for the ambient case at $V$ and for the ambient and proper cases at $S$.
It constructs the induction matrices and diagonal integrals using
`IntervalIntegrals.ordinary`, with semisimple support from the original
Levi data. The expansion at each identity part and its finite rational
indexing then follow by `enlargementOfIntegrals`.

`AddedFamily` fixes the enlargements on a cofinite set of places. The
complement accounts jointly for the exclusions in the whole Levi family.
`exclusions` puts this complement in the ambient field of `PlaceExceptions`,
whose union `bad` also excludes $V$. `placeData` retains these particular
choices when supplying the levels at $S=V\cup\{q\}$.

The construction takes the named statements on lifting, restriction,
measured induction, projection, interpolation and diagonal comparison.
It also requires the raw families, Hecke realization, matching and toral
conditions, original data and the indicated families of added-place data,
including the ordinary expansion and strict-inclusion splitting laws.
The restriction column and extension comparisons between different
members remain separate hypotheses in `PlaceData.HasClasses`.
