# Proof of unramified descent

`unramifiedDescent` proves `UnramifiedDescentStatement` from the module
`Unramified`. The proof follows the reduction on p. 1182 of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1: it suffices that the endoscopic character satisfies the ordinary descent
law (1) of p. 1181, given the stable descent law (2) of the same page. The
Lean proof has two steps.

## Transfer intertwines the two descent laws

`UnramifiedSystem.transfer_stableStep` is the first conjunct of the
statement. It fixes an ambient Levi, expands the transfer sum and
interchanges the finite sums over translates and over pairs of intermediate
Levi spaces. For one pair $(P,Q)$, compatibility supplies the
complementarity of the Levi spaces, $A_P A_Q=T$ and the nonzero relative
index. With these hypotheses `descentFibre` (module `DescentFibreProof`)
constructs the set $U$ of classes projecting into both intermediate supports.
Compatibility places $U$ inside the ambient support. On the ambient support
outside $U$ the summand is zero by the definition of `stableStep`. On $U$,
compatibility supplies the inclusions of centres required by `descentFibre`.
Its sum formula replaces the transfer of this stable summand by the ordinary
measure coefficient times the product of the two intermediate transfers.
Summing back over the pairs gives exactly `ordinaryStep`.

## Propagation along weight trees

Induct on the tree. At a leaf, finiteness of the Levi type combines the given
filter equalities into one eventual equality of functions on all Levi spaces.
At a join, intersect the two eventual sets, substitute the induction hypotheses
and apply the preceding identity for `stableStep`. This proves equality with
the endoscopic value for every tree. Transitivity and symmetry of eventual
equality then give both directions of the comparison for two decompositions.
