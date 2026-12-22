# Composition factors of the two upper inductions

In the proof of Lemma 6.4.3(1) of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §6.4, pp. 111–113, the multiplicity comparison uses
equality of the Jordan–Hölder factors of the two orders of induction.
Here is a derivation by varying the exponents before restricting to the
marked parameter.

Write $z$ for `exponents b e 0`. For an upper mixed series `U`,
`GenericReordering U e` says that every neighborhood of $z$ in the full
parameter space contains a point where the inductions `P₂` and `P₁` are
equivalent. This does not require the reordering map at $z$ to be an
isomorphism. Generic equivalence is a separate hypothesis in addition to
the [rational presentations](MixedPoles.md).

`Presentations.reorderFactors` compares any model $A$ equivalent to
`P₂` at $z$ with `P₁` at $z$. Finite length of either suffices. In detail,

1. Admissibility of `P₁` at the origin propagates by its compact charts.
   Choose one point of equivalence and deduce admissibility of `P₂` there.
   Its charts now give admissibility at $z$ and hence for $A$.
2. The presentations of the first two arrows give entire source twists.
   [Character convergence](SeriesCharacter.md) yields limits on each
   Schwartz–Bruhat test along the neighborhood filter of $z$. The two
   values agree frequently by equivalence. Uniqueness of the limit and
   the change of model give equality of the two limiting distributions.
3. [Finite expansion](../../Representation/Character/FiniteExpansion.md)
   transfers finite length to the other limit. The theorem
   `OccurrenceTest.factors_of_distribution` then
   [matches both composition series](../ECR/CharacterFactors.md),
   including repeated factors.

`Presentations.sortedFactors` compares the actual coarse sorted model with
the first reordered column on the marked line. The equivalence from the
coarse model to the second series is the composite of induction in stages
(`Refined.source`) with the inverse of the fine chart (`Charts.fine`).
`Presentations.sortedFactorsOfLevi` reduces the remaining length hypothesis
to finite length of the fine Levi representation and preservation of finite
length by normalized induction for that parabolic.
