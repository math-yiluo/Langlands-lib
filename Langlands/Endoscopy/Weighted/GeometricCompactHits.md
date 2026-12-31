# Local compact labels on adelic degree hits

Use a degree cut as in `GeometricDegreeCut`, a twist $j$, a product of
compact subgroups $K_i$, and a finite set of places $Z$. Suppose on each
matching tuple $c$ the sample stabilizers $L_i(c)$ are contained in the
compact subgroups, have finite index there, and coincide with them off $Z$.
Under the hypotheses for the product orbit table, `CompactHits` indexes a
matching tuple, an accepted degree, and a point of
$$
\prod_{i\in Z} K_i/L_i(c).
$$

`compactEquiv` identifies the compact points of the table with this set.
For a fixed tuple and degree, the table takes its compact subgroup and
stabilizer inside the group of lifts. The compact subgroup already lies in
the group of lifts. Forgetting the extra membership condition is an
isomorphism to the original compact subgroup, and the two coset relations
both test membership of $x^{-1}y$ in the original adelic stabilizer. The
quotient equivalence of `RestrictedLevels` then gives the indicated product.

When the matching tuples and their degree sets are finite, `table_card`
substitutes the product formula for the stabilizer index into the orbit sum
of `FrobeniusTruncation`. The result is the centralizer factor times
$$
\sum_c |\operatorname{hits}(c)|\prod_{i\in Z}[K_i:L_i(c)].
$$

Finally, suppose a map from the chamber integral's labelled hits to
`CompactHits` has fibres of constant cardinal $q^n$. Composing with the
inverse of `compactEquiv` preserves that cardinal by an equivalence of the
fibre subtypes. `lifted` uses this map and the degree cut's orbit table to
construct the `LiftedOrbits` data of `CentralizerHitTrace`. The local count
of lifts is a hypothesis of this construction.
