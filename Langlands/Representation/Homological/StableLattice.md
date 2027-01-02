# Stable lattices and a uniform bound on flag length

The vertices for the flag resolution are constructed in a topological abelian group $E$. Suppose a group $T$ acts by continuous additive automorphisms. For $t\in T$, `Contracts E t` says the powers $t^n$ eventually send each compact set into each given neighborhood of zero. A `StableLattice E t` is a compact open additive subgroup $L$ with $tL\subseteq L$. This auxiliary notion only requires stability under the chosen element.

Order the vertices by inclusion. Their join is the subgroup sum, which is open because it contains an open subgroup and compact as the image of a product of compact sets under addition. Scaling respects these sums, so stability passes to joins. `scale` sends $L$ to $tL$. It preserves joins, decreases every vertex and has iterates $t^n L$. The contraction hypothesis applied to a compact lattice and an open lattice gives the last condition of `Shrink`.

## Index calculation

`stepIndex L` is $[L:tL]$. If $L$ is open and $U$ compact, the restriction of $L$ to $U$ is an open subgroup of a compact group, giving finite quotient. Thus the natural number `L.relIndex U` is nonzero. For $L\subseteq M$, compute $[M:tL]$ using the intermediate groups $L$ and $tM$ to obtain

$$
 [L:tL]\,[M:L] = [tM:tL]\,[M:tM].
$$

Scaling preserves relative index. Cancellation proves equality of step indices for comparable vertices. Comparison with $L+M$ then gives `stepIndex_eq` for any two vertices.

For a nonempty strictly increasing flag beginning at $L$ and contained in a compact subgroup $U$, `length_le_relIndex` bounds its length by $[U:L]$. The singleton case uses positivity. If $M$ is the next vertex then $[M:L]\ge 2$ by strictness, so multiplicativity and the induction bound $[U:M]$ absorb the extra vertex. For `Near scale`, every vertex $M$ in the flag satisfies $tM\subseteq L$. Take $U=t^{-1}L$ and scale to identify $[U:L]=[L:tL]$. The empty flag satisfies the same bound trivially. This proves `length_le` with the step index of any chosen lattice, independently of the flag.
