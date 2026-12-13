# Refinement of conjugacy classes in a chart

The class comparison in Clozel (1990), §6.1, pp. 282–285 involves two
systems of representatives. `ChartRefinement` records an ambient index and
a conjugator for every chart representative. These exist by the covering
property of the ambient representatives. When each ambient class meets a
specified subset, `exists_representatives_in` also permits choosing the
ambient representatives inside that subset.

The fibre of the index map enumerates precisely the chart classes of one
ambient orbit when the chart set is the restriction of the ambient set,
the latter is stable under twisted conjugation, and the twists agree.
Indeed, covering in the chart gives a representative for any point of the
orbit lying in the chart. Distinctness in the ambient group forces its
index to be the prescribed one. Distinctness in the chart then excludes
duplicates. `sum_fibre` sums over this partition by finite reindexing.
