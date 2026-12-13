# Composing polynomial intertwining operators

These are algebraic details of the multiplication argument for the standard
operators in Casselman (1980), *The unramified principal series of p-adic
groups I. The spherical function*, §3, pp. 397–399. They extend multiplication
to the cleared families, including at the zeros of the clearing factors.

For $u w$ use the intermediate character obtained by translating by a compact
representative of $w$. The intertwining relation preserves the fixed space for
any open subgroup. Thus for each sample of the outer row one can substitute a
row for the inner operator. Reindex the resulting finite dependent sum by an
initial interval. Its torus points are the products of the outer points acted
on by $w^{-1}$ and the inner points. This preserves uniformity in the character.
By uniqueness from compact restrictions, the inner operator sends a standard
spherical vector to its numerator times a standard vector. Linearity gives the
product of numerators, even when the first numerator vanishes.

In `step`, the new inversion has coroot transported to the simple coroot and
the same rank-one kind. Valuation equivariance and triviality on the valuation
kernel identify their parameters. Inserting the inversion thus multiplies both
clearing products by the expected factors. For each representative $n$ of the
product use the shorter representative $s^{-1}n$ in `integral_product`.

In `identity`, a compact representative of the trivial Weyl class lies in the
torus. Normalization of the opposite subgroup and disjointness of the two
radicals force its integration subgroup to be trivial. It has level volume
one, and left translation by the inverse representative contributes the unit
scalar. This proves the integral formula for the identity operator.
