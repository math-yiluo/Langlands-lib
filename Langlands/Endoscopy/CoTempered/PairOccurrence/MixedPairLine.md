# Bounded lines and marked summands with a full pair occurrence

The first assertion uses [models for actual occurrences](MixedBounded.md) to give a [bounded segment](MixedSelectionTable.md).

`PairOccurrence.MixedPairLineStatement` is a conditional reduction in [AGIKMS, §7.6, step (c)](https://arxiv.org/abs/2410.13504v3). It applies `MixedPairTower.Result` in two places in the mixed comparison.

* A chain with the same initial block can use the given tower for the residual or enlarged parameter. For a segment with full pair operator $Y.A=A$ and shortened operator $Y.B=I$, the premise `PairOccurrence.MixedBounded.Models` requires the negative models only for pairs in which the two-copy member $s$ occurs in the full induction from the stripped member $b$. In addition, the powers $A^l$ on $s$ and $I^l$ on $b$ must give the prescribed singletons, where the bottom multiplicity is $2+2l$. The positive operator in these models is $U$. At each higher length through the end of that chain the statement requires finite induction and commutation with $U$. The conclusion is the segment used by `PairOccurrence.MixedSelectionTable`, with the same occurrence condition on its models.
* At the positive mark the two realized presentations must have the Jordan–Hölder multiplicities given by the same full induction. A single degree bound at the marked length and raising presentations in range give the bounded family comparisons down to the initial length. The hypotheses include the pair derivative and evenness laws where needed, commutation, family membership for the outer residual group and the local endpoint data in the equal-length case. The conclusion is a `MixedComponentTableAssembly.Line` for the given mixed action and base fiber.

The positive operator and component scope are fixed throughout. The tail model and local endpoint hypotheses retain their representation-theoretic content.
