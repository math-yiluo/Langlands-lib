# Perverse comparison at a Levi and its descendants

The purpose of `LeviPerverseComparison` is to apply `PerverseTwistedSum` to the two families of traces entering `LeviTraceExpansion` and `FineStableReconstruction`. All the comparisons use a common finite field $k$, coefficient prime $\ell$ away from its characteristic and ring map $\varphi:\overline{\mathbb Q}_\ell\to\mathbb C$. Write $q=\#k$.

For a separated finite type scheme $X/k$, `WeilTrace.OpenRealizationAt` requires a common degree-one point, an arithmetic complex with prescribed trace $a$ after applying $\varphi$, and a finite family of Weil complexes with prescribed traces $b_i$. It asks for `OpenSum` with exponents $r_i$, including the comparison of arithmetic perverse semisimplifications on an open and the absence of boundary subquotients. `OpenRealization` quantifies over such a base. Applying `OpenSum.map_trace_one` and substituting the traces gives
$$a=\sum_i q^{r_i}b_i.$$
The point need not belong to the open.

`LeviCoset.TraceData.Perverse` imposes this condition separately for each central twist of the original datum, using precisely the fine elliptic parameters at the twist. `NodeTraces.Perverse` does the same for the trivial datum at each eligible node. The base and complexes can vary with the twist. In both cases $r_i$ is $d$ times the difference between the parent and child root counts. The preceding formula thus gives the respective scalar decompositions.

For an admitted coset, `expansion_of_perverse` also assumes the original count and the ordinary counts at eligible nodes with their index and volume factors. It recovers the fine stable counts by `NodeTraces.stableCount`, using $q\ne0$, and then applies `TraceData.expansion` to obtain the elliptic expansion at the given Levi. The construction of complexes and verification of the point counts remain hypotheses of this implication.
