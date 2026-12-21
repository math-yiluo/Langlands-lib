# Recovering graded multiplicities from an alternating sum

This is a length category reduction for the last implication in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.8. The intended invariant is the entire family of arithmetic trace functions, and the intended condition separating degrees is purity in distinct weights. The lemma isolates the algebra required once these properties have been established.

## Signed counts

For a finite set $s$ of integer degrees and lists $l_i$ of labels, `signedMultiplicity` is the finitely supported integer function

$$
   c_l(x)=\sum_{i\in s}(-1)^i \operatorname{count}(x,l_i).
$$

The construction sums signed basis vectors. Suppose the labels of both families $l_i,t_i$ lie in prescribed sets $P_i$ which are pairwise disjoint for $i\in s$. The function is supported on their union. On $P_i$ it reduces to the ordinary count in degree $i$ times $(-1)^i$, since no other degree contributes.

For any function $f$ into an abelian group, applying the linear combination map of $f$ to $c_l$ yields the alternating sum of the sums of $f$ over $l_i$. If the values of $f$ on the union are linearly independent over the integers, equality of these alternating sums gives $c_l=c_t$. For a label in $P_i$, cancellation of the unit $(-1)^i$ recovers equality of its two counts in degree $i$. Counts of labels outside $P_i$ vanish there. `perm_of_alternating_sum` therefore gives a permutation in each degree.

## Application to semisimplifications

In an abelian length category, `constituentClasses` takes a predicate to the set of isomorphism classes admitting a simple representative with that property. In `common_of_alternating_sum`, both graded families satisfy the same degreewise condition on simple subquotients. For the degrees in $s$ assume disjointness of the corresponding sets of classes and integer linear independence of the additive invariant on their union. Choose [factor lists](FactorList.md) and express the additive invariant by summing over them. The permutation result then gives a common semisimplification in each degree in $s$. This argument does not require a chosen Jordan–Hölder filtration.
