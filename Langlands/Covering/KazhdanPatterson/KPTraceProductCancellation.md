# Cancellation in two normalized product comparisons

`KPTraceProductCancellationStatement` abstracts a finite algebraic step in comparing trace products with and without one distinguished place. At every other place, assume every expansion of the linear function $L_v$ in the fixed list $R_{v,i}$ has coefficient vector of Euclidean norm one. Suppose the product of the $L_v$ expands in the products of the $R_{v,i}$ with natural multiplicities $m$. In the second comparison an extra factor $L_0(y)$ occurs on the left and each term on the right acquires a factor $R_{0,j}(y)$. The map $q$ records the tuple of indices at the original places for each such term. Both comparison identities are hypotheses.

`kpTraceProductCancellation` proves there is a tuple $i$ of multiplicity one for which
$$L_0(y)=\sum_{q(j)=i}R_{0,j}(y)$$
for every $y$. No norm assumption is needed at the distinguished place.

The zero expansion would contradict the norm condition if any $L_v$ vanished identically. Thus `kpTraceProductIsolation` supplies a multiplicity-one tuple. From the local expansions supplied by `kpTraceProductNorm`, the parallelogram argument in `local_kernel` gives linear independence at every original place. For fixed $y$, group the second expansion by $q$ and subtract $L_0(y)$ times the first. Applying `product_kernel` from `KPTraceProductNorm` to this zero combination extracts its coefficient at the chosen tuple. This proves the formula without choosing phases at the distinguished place.
