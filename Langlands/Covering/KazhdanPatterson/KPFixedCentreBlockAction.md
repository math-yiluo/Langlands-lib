# Product integration with an outside compact level

`kpBlockWeight` on $(\prod_i G_i)\times H\times K$ is the product of
Schwartz–Bruhat weights $f_i$ at finitely many places and an integrable
weight $b$ on $H$, independent of the compact group $K$. Use local Haar
measures, a sigma-finite measure on $H$ and Haar probability on $K$.

Let $R$ be a strongly continuous unitary action of this product. Suppose its
$G_i$ and $K$ actions come from a norm-preserving action $\pi$ of a group
$A$ via $\iota_i$ and $j$ respectively. Assume the local actions commute
at distinct places and the occurrences of the smooth models $\rho_i$
separate operators. If $X$ acts by integration against $b$ on the $H$
coordinate, `kpBlockWeight.action` identifies the product integral with
$$
\operatorname{localProd}\bigl((\rho_i(f_i))_i\bigr)\circ X\circ P,
$$
where $P$ projects orthogonally to the vectors fixed by $j(K)$. This is
the operator used in `KPFiniteProductTraceStatement` with that projection.

The proof uses `RestrictedTensor.integrate_prod` twice.
`integrate_finProduct` handles the selected places in the order of `Fin n`.
The local operator identity for integrated actions and `localProd_perm`
convert this into the product indexed by `Finset.univ.toList`.
For `kpCompactAverage_projection`, left invariance makes the average fixed,
and `UnitaryOccurrence.proj_map_of_mem` shows that projecting before or
after each group action gives the same projection of the vector. The
probability normalization therefore gives exactly $P$.
