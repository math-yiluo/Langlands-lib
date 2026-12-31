# Local conjugation via commuting pairs

Keep the embedding $\iota$ of the norm-one subgroup, compact Cartan $H$, `IsConnectedRealPoints` hypothesis and translated patch $b\iota(V)$ of [the regular-square argument](ProductRealRotationTraceSupport.md). Assume $b^{-1}\iota(H)b\subseteq\iota(H)$. For a set $W$ in the norm-one group, `commutesWithImage` consists of elements of the ambient group commuting with some element of $\iota(W)$.

Given any regular $t\in H$, `eventually_mem_saturation_of_commutesWithImage` supplies a neighborhood $W$ of $t$. For $x$ sufficiently close to $b$ the following two conditions suffice for conjugacy into $b\iota(V)$ by the embedded norm-one subgroup.

* $x$ commutes with an element of $\iota(W)$.
* Every conjugate of $x$ by the embedded norm-one subgroup lies in the left coset of that subgroup by $b$.

The proof uses `eventually_exists_cartanConj` to conjugate the partner into $\iota(H)$ by an arbitrarily small conjugator. Its conjugate $\iota(a)$ remains regular in the Cartan, and the corresponding conjugate $z$ of $x$ commutes with $\iota(a)$. Thus $b^{-1}z=\iota(k)$ conjugates $\iota(a)$ back into $\iota(H)$. Regularity puts $k$ in the normalizer. By `eventually_cartan_of_normalizer` and the embedding hypothesis, shrinking the neighborhoods forces $k$ into $V$.

`eventually_mem_saturation_of_commuting_limit` applies this result to two families along a filter, converging respectively to $b$ and $\iota(t)$. The second must eventually lie in the embedded subgroup, and the two families must eventually commute pointwise. This allows the use of a commuting partner other than the square when the square is singular.
