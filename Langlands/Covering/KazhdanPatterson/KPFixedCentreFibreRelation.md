# Locally finite integral character relations

Fix a family of admissible representations indexed by $j$, a member $i$
and a place $w$. Keep all indices agreeing with $i$ away from $w$.
`HasKPFibreRelation` requires finite support of their traces on each
Schwartz–Bruhat test at $w$, together with vanishing of their sum on
those tests supported in a specified set $L$.

`HasKPIntegralRelation` concerns a distribution $\chi$ and a set $B$ of
distributions. It requires a positive integer $m$ and a fixed indexed
family $\phi_j\in B$ such that only finitely many $\phi_j(t)$ are nonzero
for any test $t$, and

$$
  \sum_j \phi_j(t) = -m\chi(t)
  \quad\text{if } \operatorname{supp}(t)\subseteq L.
$$

Both $m$ and the family, including repetitions, are independent of $t$.
No uniform finite bound on the number of terms is imposed.

## Switching the second auxiliary place

These are internal consequences of the comparison and selection tools
in `KPFixedCentreThreeTypes` and `KPFixedCentreFibreZero`. Assume the family
and targets irreducible. At distinct places $a,b,w$, suppose the member
matches the target at $a,w$ and has nonzero trace on the second test in a
comparison at $a,b$. `HasKPTypeComparison.finiteFibre` uses extraction to
obtain a contributing copy at $a$, equivalent there to the member. Thus the
whole fibre is visible on both auxiliary tests. For each other place besides
$w$ choose a test detecting the member. Inserting any test at $w$ into these
singleton lists gives finiteness by `HasKPFiniteTestLists`.

Assume also a mismatch at $b$ and comparisons at $a,w$ for every test at $w$
supported in $L$ detecting the target, with at least one such test.
`HasKPTypeComparison.fibreRelation` applies `HasKPTypeComparison.zeroFibre`
to each detecting test. Adding a fixed detecting test to any remaining test
supported in $L$ and subtracting its identity gives the desired vanishing.

## Separating the selected type

`HasKPFibreRelation.integral` takes $\chi$ to be the character of the
irreducible local model of $i$ at $w$. That character is nonzero by
`CharacterSeparation.exists_distribution_ne_zero`. Local finiteness on a
test detecting it bounds the whole class of equivalent copies, including
$i$. Their number gives $m$. Removing these copies from the sum leaves the
negative multiple. Discard the remaining indices invisible on $L$. The
conclusion holds for any $B$ containing the characters of all remaining
visible inequivalent members of the fibre.
