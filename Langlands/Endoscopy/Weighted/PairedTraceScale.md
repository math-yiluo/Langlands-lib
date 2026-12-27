# The lattice factor in the paired trace comparison

Fix an intermediate Levi $L$ in a paired interval. Let $\Lambda_i$ be the two images of the integral center equations in the common rational space, and let $H_i$ be the corresponding images after saturation in each original character lattice. Take $K=\Lambda_1\cap\Lambda_2$ as the common unit for lattice indices. Commensurability gives both indices $[\Lambda_i:K]$ finite and positive.

## Component orders and the coefficient

`CenterPresentation.traceScale` uses the reciprocal covolume of $H_i$ relative to $K$, expressed as an index, together with the orders $c_{i,0},c_{i,L}$ of the two component groups. By `common_index` the resulting scalar is

$$s_i=[H_i:K]\frac{c_{i,0}}{c_{i,L}}=[\Lambda_i:K].$$

In particular `PairedInterval.scale_ratio` gives

$$\frac{s_2}{s_1}=\frac{[\Lambda_2:K]}{[\Lambda_1:K]}=\operatorname{relativeIndex}(\Lambda_2,\Lambda_1)=\operatorname{pairedScalar}(M,L).$$

The final step uses `PairedInterval.index` for the two coroot images. The order of the lattices fixes the direction of the multiplier.

## Cancellation

The signed root bijection takes the second root set at $L$ onto the first, so the two cardinalities coincide. For a table $T$, `Table.FineCounts` prescribes a common function $f$ of the intermediate Levi and a function $c$ of normalization constants. It requires the two identities

$$f(L)=c(L)q^{d|\Phi_{i,L}|}s_i S_i(L),\qquad i=1,2,$$

where $S_i(L)$ is the stable recursion on the corresponding side of $T$. If $q\ne0$ and $c(L)\ne0$ for each $L$, `compare_traces` cancels the common factors and divides by $s_1$. Applying this at each Levi gives `matches_of_fineCounts`. No division by the trace or by an orbital value is needed. The count identities and their common normalization are hypotheses here.
