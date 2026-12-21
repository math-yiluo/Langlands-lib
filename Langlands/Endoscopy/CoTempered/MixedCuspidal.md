# Cuspidal presentations for iterated induction

`CuspidalAt D A i` records $A$ as an actual subquotient of an ordered
induction of supercuspidals, with the representatives of the inducing
data and the equality $k-1=i$ for their number $k$. This is an auxiliary
form of the support condition used in applying opposite induction twice
in the mixed comparison of AGIKMS, Proposition 4.5.2 (arXiv:2410.13504v3,
pp. 94–95). The module derives its properties from the cuspidal
presentation lemmas for ordinary general linear groups.

For positive rank, `CuspidalAt.support` uses `glCuspidalTensor` to obtain a
finite length quasicuspidal Levi representation and hence `SupportAt`.
Equivalences and changes of the ambient rank along equalities preserve
the presentation. `standard` composes the quotient from the cuspidal
members of the segment heads with the standard quotient map.
`ofSupport` unpacks an irreducible supercuspidal support. For `socle` and
`head` the member representatives realize the increasing segment induction
itself, so the injection or surjection gives the desired subquotient.

`CuspidalAt.product` uses `BinaryCuspidalSupport.productOccurrenceData`
to concatenate the two lists and exhibit the binary induction as a
subquotient of the new cuspidal induction. For positive ranks, both lists
are nonempty, so the new index is $(k-1)+(l-1)+1$. This proof works for
reducible factors as well.
