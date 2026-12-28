# Stabilizer quotients on a finite set of places

Let $c$ be a restricted tuple of labels in `OrbitFamily`. Write $H_i$ for
the stabilizer of the chosen local representative and $H$ for the adelic
stabilizer of the glued coset. By `fixes_iff`, $H$ consists of the adeles
belonging to $H_i$ at every place. Given local subgroups $K_i$, let $K$ be
the subgroup of adeles belonging to every $K_i$. In particular $H\le K$ if
$H_i\le K_i$ everywhere.

Suppose $K_i\le H_i$ outside a finite set $D$. `levelEquiv` gives the
isomorphism
$$
  K/(K\cap H) \simeq \prod_{i\in D} K_i/(K_i\cap H_i).
$$
The projection from $K$ is onto because local representatives on $D$ extend
by the identity off $D$. Its kernel is $K\cap H$ since membership in the
stabilizer is automatic for elements of $K$ away from $D$. The first
isomorphism theorem applies by commutativity of the centralizers.
`stabilizer_index` computes the resulting relative index as the product of
the local relative indices. Thus nonzero local indices on $D$ give the
nonzero index required in `Truncation.table` when this product level is used.
No compactness assumption is needed for the isomorphism.
