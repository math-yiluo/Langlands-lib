# Proof of independence by the Euclidean coefficients

`decomposition_independent` proves `DecompositionStatement`, the assertion
following (1) on p. 1181 of Mœglin–Waldspurger, vol. 2, X.4.1, directly from
the recursion.

## Volume factors

For subspaces $U,W$ write $d(U,W)$ for the Euclidean measure factor with
target $U+W$ (`GMFamily.measureFactor U W (U ⊔ W)`). `factor_comm` shows
`measureFactor U W Y = measureFactor W U Y` for every target `Y`: swapping
the two orthonormal bases preserves Gram volume, hence the coefficient is
symmetric. For a direct sum of three subspaces the key identity is

$$
 d(U,W)d(U+W,Y)=d(W,Y)d(U,W+Y).
$$

`join_volume` forms bases of the spans of two independent lists and applies
`GMFamily.gramVolume_sum_eq_measureFactor` to their concatenation. The Gram
volume of the result is the product of the original volumes times the measure
factor. `measureFactor_assoc` applies this twice in each order to bases of
$U,W,Y$. The two lists differ by the associativity bijection of disjoint
unions. Their Gram volumes coincide. Cancel the three positive basis volumes.

## From a triple to a tree

By definition the coefficient `descentD` of a listed pair $(P,Q)$ of
`pairs L` is the measure factor of the relative spaces $U_P,U_Q$ with target
$U_L$. Under `FullPairs` one has $U_L=U_P+U_Q$, so it is $d(U_P,U_Q)$.

`ordinaryStep_comm` reindexes the sum by `UnramifiedSystem.flipPair`, which
sends $(P,Q)$ to $(Q,P)$; by `FullPairs` the swapped pair is listed again,
and the map is its own inverse. `factor_comm` gives equality of the summands.

For `ordinaryStep_assoc`, write the nested sums as sums over dependent pairs
of indices: `LeftTriples L` consists of a listed pair $(P\vee Q,R)$ of
`pairs L` together with a listed pair $(P,Q)$ of `pairs (P ⊔ Q)`, and
`RightTriples L` of a listed pair $(P,Q\vee R)$ of `pairs L` together with a
listed pair $(Q,R)$ of `pairs (Q ⊔ R)`. The bijection `regroup`, with
components `rotate` and `unrotate`, carries $((P,Q),R)$ to $(P,(Q,R))$. The
join rule and the modular lattice laws for subspaces give all direct sum
conditions in the new grouping and also in the inverse grouping. The volume
identity proves equality of the summands.

`WeightTree.eval_perm` is stated for any evaluation of trees into a type with
a commutative and associative binary operation satisfying the join rule. For
each tree, folding its leaf list from the right gives the value of the tree.
An optional accumulator represents the empty suffix without choosing an
identity for the operation. Associativity proves agreement of the fold with
the tree recursion. Commutativity and associativity allow two successive
leaves in the fold to exchange positions, so `List.Perm.foldr_eq` gives
independence under arbitrary permutations of the leaves. `ordinary_perm`
applies this to `UnramifiedSystem.ordinary` with `ordinaryStep`. Finally
`unramifiedDescent` transports the ordinary equality to the endoscopic sums
on the given filter.
