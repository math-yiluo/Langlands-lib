# Permuting the rational unipotent indices

This is a reindexing used in passing from the rational orbital coefficients
in Arthur, *A stable trace formula I. General expansions*, (2.4) and (2.6),
to the rational orbit sum of *A stable trace formula II. Global descent
formulas*, (1.4). Let $s$ be the chosen rational semisimple lift. Suppose
$g^{-1}sg=zs$ with $g$ rational in its component and $z$ in the rational
central kernel. The index set consists of the $S$-conjugacy classes of the
descendant which contain rational unipotent representatives.

`RationalPair.exists_move_fixed` translates a rational pair by $z$ and
conjugates by $g$. Its semisimple coordinate returns to $s$ and its local
unipotent coordinate is conjugated by the diagonal image of $g$.
`InvariantTerm.existsUnique_conjugateBy` applies `existsUnique_pairAt` to
this moved pair. It gives precisely one target index up to the local action
of the connected centralizer.

For the inverse, `RationalPair.ConjugateBy.reverse` conjugates the inverse of
the local correction by the diagonal image of $g^{-1}$. This remains a
neutral correction by `RationalPair.InNeutral.transport`, using
`RationalComponentRatioStatement`. The reversed central relation has factor
$z^{-1}$. Uniqueness in both directions now gives the two inverse identities
for `InvariantTerm.pairPermutation`. The lemma `pairPermutation_iff` identifies
its graph with `RationalPair.ConjugateBy`. This construction needs no finiteness
or measure assumptions.
