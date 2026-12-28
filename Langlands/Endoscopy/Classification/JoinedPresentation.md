# Joining two nested parabolic presentations

Let $q$ present the ambient parameter and let $n$ present the residual parameter of $q$. `Presentation.joined` constructs a single presentation with the residual key of $n$. The only extra hypothesis, `Aligned`, asks that the test for good type agree at the two levels on each GL block of $n$. The construction uses the ordering and boundary convention of `StandardDegree` and the presentation data of `LocalIntertwining`.

The GL list is the inner list followed by the outer list. Transitivity of the family condition retains the even discriminant or the unitary extension. The two degree balances add, and the multiset of the joined list is the sum of the two GL multisets. Each block is self-dual by its original presentation. At a split even endpoint the first block comes from $n$ if its list is nonempty. Otherwise the empty-list condition identifies the residual keys, and the boundary condition of $q$ applies. If both lists are empty the two empty-list equalities compose.

`joinPositions` uses the decomposition of the sum of the two finite index sets and the good-type comparison to identify the good GL positions. `joinPlaces` distributes the two Boolean copies of each position over that sum. It applies the inner equivalence on the retained and inner positions, then the outer equivalence. `joined_keep`, `joined_inner` and `joined_outer` compute the resulting places. In particular this construction keeps track of the actual two copies when a block type repeats.

The result constructs presentation data. The equivalence between smooth induction in stages and induction for this presentation, with its normalized operator formulas, is a separate representation-theoretic question.
