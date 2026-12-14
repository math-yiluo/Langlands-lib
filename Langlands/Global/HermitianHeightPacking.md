# Packing bounds for symmetric graph heights

The finite set `relatedPairs s rel` consists of the ordered pairs in `s` satisfying the relation `rel`. The intended application takes the relation to mean that the second element is the first multiplied on the right by a symmetric element. These estimates are derived here to bound the number of frequencies having a short graph vector.

For a family of points with mutual distances at least $δ>0$ in a ball of radius $R≥δ$, `card_le_of_height_separation` bounds its cardinality by $(3R/δ)^d$ in real dimension $d$. The open balls of radius $δ/2$ about the points are disjoint and lie inside the ball of radius $3R/2$. Additive Haar scaling gives the bound after cancellation of the small ball volume. `card_le_of_subspace_separation` applies this inside any subspace containing the points.

Suppose `t` is a subset of `s` and the relation on `s` is symmetric. If every fiber has size at most $B$, and every fiber missing `t` has size at most $D$, `card_relatedPairs_le` gives $|t|B^2+|s|D$ as an upper bound. Indeed, the first coordinates whose fibers meet `t` lie in the union of the fibers over `t`, of size at most $|t|B$.

In `card_relatedPairs_height`, assume the ambient dimension is $2n$, the points of `s` are $δ$-separated, and each fiber lies in a subspace of dimension at most $n$. Take radii $δr^3$ for `s` and $δr$ for `t`, with $r≥1$. If two distinct points in a fiber at distance less than $δr$ force that fiber to meet `t`, packing gives $B=(3r^3)^n$ and $D=(3r^2)^n$. Packing the two ambient sets as well yields the bound $(3^{4n}+3^{3n})r^{8n}$.
