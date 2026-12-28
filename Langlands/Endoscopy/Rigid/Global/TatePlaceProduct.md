# Counting places in the product for Tate's diagram

For indices $i\le j$ and a place $v$ of the base field, write $Q_j,Q_i$
for the two global quotients and $D_j,D_i$ for the corresponding local
quotients at the chosen lifts. Denote the projections by $P,p$ respectively.
The local groups embed compatibly in the global groups. This module gives
the counting step in the tower comparison for the second component of
Tate's class in Kaletha, *Global rigid inner forms and multiplicities of
discrete automorphic representations*, §3.1.

`project` sends $b\in Q_j/D_j$ to the coset of the projection of its
chosen representative. `project_mk` shows that every representative gives
the same answer, and `project_smul` gives equivariance. `aboveSet` is the
finite fibre of this map. If the image of $b$ is $qD_i$, right multiplication
by a lift in $D_j$ adjusts a representative $r$ of $b$ to satisfy $P(r)=q$,
since $p$ is surjective (`exists_rep`). All such representatives are now
$r d$ for a unique $d\in\ker p$. Thus `count_over` counts them with
`multiplicity` equal to $m=|\ker p|$.

For any commutative monoid, grouping by cosets converts the product over
$P^{-1}(q)$ of $f(rD_j)$ into the product of $f(b)^m$ over the distinct
places above $qD_i$ (`prod_fibre`). Translation reindexes these products
by equivariance (`prod_shift`). Finally `weighted_eq` applies the count
at the place specified by an entry of a family, computing the weighted
product of `TateTower`.
