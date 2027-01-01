# Two inner presentations with a common duality

`MixedImageComparisonStatement` constructs the [component comparison rows](MixedComponentComparisonRows.md) used in [AGIKMS §7.6, step (c), pp. 132–136](https://arxiv.org/abs/2410.13504v3). It combines the [Jacquet order](MixedImageOrders.md) at actual pair occurrences with the [comparison on the invariant image](MixedImageScope.md).

Fix case (4c), coordinates, replacement pair $P$, Jacquet table with its data and scope, Weil family and duality $J$. Assume the implications in `MixedImageComparison.Lemmas`, the tensor catalog and line shapes, standard range, binary temperedness, packet input and component-tempered input at the original group. Also assume normalization of $P.p$, agreement of the coordinate and family representations and the order results. For every selection on the given table with duality $J$, tempered starting key and good type, assume `MixedImageScope.Source` at its duality.

`MixedImageComparison.Comparisons` gives the following data over a common diagonal presentation.

* A `Row` fixes the duality of the selection to $J$. It gives the geometry with its segment at the swap occurrence, models for every prepared row, splitting images for realized dual counts, existence inputs for realized original counts and marked induction and Jacquet data.
* In the ordinary case the aligned row has inner reorderings for all realized inner counts. In good type it has ambient data and `Extra`, including the previous derivative comparison, negative models and the standard embedding property. A distinct or shorter block requires a segment at the enlarged occurrence. A coincident block of length at least $t$ requires the positive line for compatible actions.
* The plane case has $b=1$, $d=t=2$ and empty base. It uses ambient data, the reordering at the specified weight and a bottom model at the enlarged occurrence.

The segment and bottom hypotheses use `PairOccurrence`. The conclusion retains normalization and supplies both kinds of rows with their orders and products. The geometric and representation-theoretic models in the hypotheses remain inputs.
