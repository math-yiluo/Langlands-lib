# Bounded lines for the mixed selection and the marked summands

`MixedPairLineStatement` is a conditional reduction in [AGIKMS, §7.6, step (c)](https://arxiv.org/abs/2410.13504v3). It applies `MixedPairTower.Result` in two places in the mixed comparison.

* A chain with the same initial block can use the given tower for the residual or enlarged parameter. This requires the negative models for the prescribed full and shortened operators. At each higher length through the end of that chain it requires finite induction and commutation with the positive operator. The conclusion is the segment used by `MixedSelectionTable`.
* At the positive mark the two realized presentations must have the Jordan–Hölder multiplicities given by the same full induction. A single degree bound at the marked length and raising presentations in range give the bounded family comparisons down to the initial length. The hypotheses include the pair derivative and evenness laws where needed, commutation, family membership for the outer residual group and the local endpoint data in the equal-length case. The conclusion is a `MixedComponentTableAssembly.Line` for the given mixed action and base fiber.

The positive operator and component scope are fixed throughout. The tail model and local endpoint hypotheses retain their representation-theoretic content.
