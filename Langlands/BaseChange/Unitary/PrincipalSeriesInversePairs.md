# Inverse pairing for complex parameters

`HasInversePairing f` means that the entries of a tuple of nonzero complex numbers can be ordered so that reversal takes each entry to its inverse. `hasInversePairing_of_perm` proves this when inversion permutes the tuple and the product is one. The lemma isolates the finite combinatorics of an inverse-stable diagonal parameter in the unitary similitude setting of Labesse's spherical trace comparison (1990, Proposition 9).

Pass to the list of entries. If some entry differs from its inverse, the inverse occurs at a different position. Otherwise all entries are self-inverse. The only possible nonidentity entry in this case is $-1$, since $x^2=1$ in the complex field implies $x=1$ or $x=-1$. If there is a nonidentity entry, removing it leaves at least one more, since the total product was one.

Thus unless every entry is one, an inverse pair can be removed. The remaining list has product one, and inversion still permutes it by cancellation of the two removed entries in the permutation relation. Induct on the length and place the pair at opposite ends of the resulting list. The all-ones case is already symmetric. `Langlands.Combinatorics.exists_equiv_of_ofFn_multiset_eq` matches occurrences of the reordered entries with the original positions, including repeated entries.
