# Conjugating an element through its regular square

Let $H$ be a compact Cartan of a real reductive group $G$ satisfying `R.IsConnectedRealPoints`. This condition says that the realization fills its algebraic hull and that the identity component of the hull is Zariski dense in it. The real Lie group can be disconnected.

Write $G_1$ for the norm-one subgroup `R.zeroGroup`, consisting of all $g$ such that $\chi(g)^2=1$ for every continuous character $\chi:G\to\mathbb R^\times$. Embed $G_1$ in a topological group $D$ by $\iota$. For $b\in D$ and a neighborhood $V$ of $1$ in $H$, `cartanCosetSaturation` is the union of the $\iota(G_1)$-conjugates of $b\iota(V)$.

`eventually_mem_cartanCosetSaturation` assumes that $b^{-1}\iota(H)b\subseteq\iota(H)$ and $b^2=\iota(t)$ for some regular $t\in H$. It gives a neighborhood of $b$ in which every $x$ satisfying both of the following conditions belongs to this union.

* $x^2$ lies in $\iota(G_1)$.
* For every $g\in G_1$, $\iota(g)x\iota(g)^{-1}$ lies in $b\iota(G_1)$.

This is a local tool for studying the support of characters in a disconnected group. For instance, both conditions hold throughout a nontrivial coset of a subgroup of index two.

## Proof

`eventually_exists_cartanConj` applies `exists_cartanConjOrbit_section` at the identity quotient class and $t$. Openness of the left quotient map lets us choose a conjugator arbitrarily close to the identity for every point sufficiently close to $t$. The resulting Cartan element remains regular by openness of the regular locus.

Apply this to the preimage of $x^2$. Thus $z=\iota(g)x\iota(g)^{-1}$ has square $\iota(a)$ for a regular $a\in H$. Write $\iota(k)=b^{-1}z$. Since $z$ commutes with its square, $kak^{-1}$ lies in $H$. By `map_cartanSubgroup_conj_eq_of_regular`, $k$ normalizes $H$. The closed subgroup $H$ has finite index in its normalizer by finiteness of the Cartan Weyl group. Hence it is open there. The embedding hypothesis lets us force $k$ sufficiently close to the identity by taking $x$ near $b$ and $g$ near the identity. It follows that $k\in V$ as required.
