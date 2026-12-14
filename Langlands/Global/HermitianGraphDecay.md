# A summability criterion for symmetric graph decay

The estimate here is derived for the series of phase integrals on a three-coordinate Hermitian space. Write $n$ for the dimension of the real skew subspace and fix a compact additive subgroup of the finite adelic algebra and a positive separation scale $δ$ as in `HermitianGraphHeight`.

The predicate `HasGraphDecay` requires a uniform bound $C$ on $|f(t)|$ and, for $r≥1$, the estimate $|f(t)|r^{9n}≤C$ whenever the graph of $t$ has no nonzero rational vector in the box of radius $δr^3$. For a division algebra with involution of the second kind, `summable_of_graph_decay` proves absolute summability and bounds the sum of norms by

$$ 3 (3^{4n}+3^{3n}) 2^{8n} C. $$

The proof uses the count of `card_shortGraphVectors_le` with coefficient $M=3^{4n}+3^{3n}$. The abstract estimate `sum_le_of_graph_decay` works inside any finite set of indices. At scale $r=2^{k+1}$, the indices outside the preceding box contribute at most $M 2^{8n} C 2^{-k}$ since $n≥1$. The first box contributes at most $MC$. The remainder on the fixed finite set tends to zero by the same decay bound. This argument requires no choice of shortest vector and gives the same bound for every finite partial sum.
