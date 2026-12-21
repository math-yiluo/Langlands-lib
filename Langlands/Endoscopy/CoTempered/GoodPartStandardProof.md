# Reading the central coefficient

`Langlands.Endoscopy.CoTempered.goodPartStandard` proves `GoodPartStandardStatement`. Evaluating the class sum at $\sigma$ gives the cardinality of the set of indices labelled by $\sigma$, cast into $\mathbb C$. A chosen index witnesses nonvanishing at its label. Conversely a nonzero coefficient gives an index, and its summand inclusion is injective by the projection identity.

The assumed Tadić occurrence gives an irreducible subquotient with the shifted standard data. By `Occurs.eq_of_equiv` from `BadInductionProof`, the equivalence of the full induction to the model of $\pi$ identifies this subquotient with $\pi$ itself. Rewriting yields the claimed standard data.
