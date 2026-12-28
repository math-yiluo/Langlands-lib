# Simultaneous comparison with a table on the coroot tower

Fix a finite lift and a diagonal branch product representing the given regular parameter. `TraceMatches` formulates a sufficient comparison for the trace identities of `DiagonalTraceComparison`. Write $q$ for the order of the constant field and $d$ for the common exponent parameter.

At each ambient Levi $N$, choose a face with space the flat of $N$, a nonzero complex scalar $a$ and a table $f$ of complex values on the nodes. These choices may depend on $N$. The comparison requires two equalities in general position.

* For every original twist, the original `productCoefficient` on this face equals `twistSum` for the table obtained by evaluating $f$ on the nodes of the initial elliptic parameters.
* At each eligible node and for every twist of the trivial datum, `nodeCoefficient` in the induced row equals `nodeTwistSum` for the same $f$. The general position condition here is in the induced frame at the top of that row.

`traceCounts_of_matches` applies `productTrace` and `nodeTrace`. The use of one table and scalar makes their outputs compatible by definition, since `sharedTraces` pulls $f$ back along the initial node map. Together the ordinary counts and decompositions witness `TraceCounts` for any place partition. The two comparisons in general position remain hypotheses.
