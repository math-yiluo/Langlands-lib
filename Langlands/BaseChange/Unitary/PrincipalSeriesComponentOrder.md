# Compatible orderings of local parameters

The module treats the finite permutation problem that arises when choosing a cyclically invariant representative of a Weyl orbit in the unitary similitude setting of Labesse's Proposition 9 (1990). Its hypotheses and conclusion concern abstract relations. This allows for the different diagonal lattices of fixed and paired components.

A `ComponentParameter n` is a relation on two integer rows $x,y$ of length $n$ and a complex unit $c$. The intended rows are the orders in two conjugate components and $c$ is a character value. `swap` exchanges rows. `reorder p` precomposes the first row with $p$ and the second with the mirror permutation $rpr$, where $r$ reverses the order of the indices.

For a paired component, `paired z l` requires a common integer $b=x_i+y_{r(i)}$ for all $i$ and specifies

$$
c=l^b\prod_i z_i^{x_i}.
$$

Reordering precomposes $z$ with the inverse permutation and keeps $l$. Swapping replaces $z_i$ by $z_{r(i)}^{-1}$ and $l$ by $l\prod_i z_i$. The two parameters can be recovered in positive rank by taking the standard basis vectors with $b=0$ and the zero vector with $b=1$. Hence if swapping gives a reordering, inversion permutes the entries of $z$ and their product is one. `hasInversePairing_of_perm` then gives an ordering fixed by swapping.

## Simultaneous choices

Suppose a set of components has an involution $b$, and relations $a_w$ satisfy $a_{b(w)}=\operatorname{swap}(a_w)$. Assume that each nonfixed component has a relation of the paired form above. At a fixed component only permutations commuting with reversal are allowed. At all other components every permutation is allowed. `choices` records the resulting set of relations, and `choices_eq` shows that permissible changes of ordering preserve it for components of the same kind.

`exists_compatible` obtains permutations at all components such that partners use mirror permutations and components with equal choice sets have identical reordered relations. First choose a relation in each distinct choice set, equivariantly for swapping. When a choice set is swap-invariant, a fixed component already has a swap-invariant relation and a paired component admits one by the product argument. Next choose a permutation realizing the chosen relation at each component, equivariantly for the mirror involution. In both applications the elementary selection lemma orders the indices and makes a free choice at the smaller member of each two-element orbit, using a fixed choice at fixed indices.
