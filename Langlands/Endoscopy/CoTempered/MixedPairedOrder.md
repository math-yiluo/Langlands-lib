# Sorting a multiset with duality

The proof of Lemma 4.1.4 in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3, §4.3), arranges the inducing cuspidals in conjugate-dual pairs around a list of distinct self-dual terms. `DualPairs.PairedOrder` gives an abstract version that also respects an increasing order of real weights.

Let $M$ be a finite multiset invariant under an involution $D$, and suppose $w(Da)=-w(a)$ for $a\in M$. The theorem `PairedOrder.exists_order` gives lists $A,B$ such that

$$
A\mathbin{+\!+}B\mathbin{+\!+}\operatorname{reverse}(D(A))
$$

enumerates $M$ in nondecreasing weight order. The middle list $B$ consists of distinct fixed points. `PairedOrder.count` gives $|A|=\operatorname{pairCount}(D,M)$, including pairs formed by two occurrences of the same fixed point.

The proof starts with `DualPairs.exists_labeling`. Induction on the multiset of pair representatives chooses a member of nonpositive weight from each pair. Replacing a member by its partner leaves the multiset sum with its dual unchanged. A merge sort orders these representatives. The middle has weight zero, and reversal restores increasing order on the dual list. These facts prove the pairwise inequality on the concatenation.

`PairedOrder.index` maps one side of pair $i$ to position $i$ and the other side to position $|M|-1-i$, using zero-based positions. The middle occupies the intervening interval. The map is injective and its domain and codomain have equal finite cardinalities. Transporting the exchange of the two sides along this bijection gives `mate`. The entry at the new position is the dual of the original entry by `mate_get`.
