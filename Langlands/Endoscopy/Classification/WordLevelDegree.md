# Reflection geometry and a single pair in degree induction

This conditional criterion for [word degree induction](WordDegree.md) combines the full orthogonal convention, the signed generators and the mixed induction in [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Remark 1.6.2, §1.10 and §7.6(c).

## Mixed parameters

`LevelChart` chooses a common field and ordered lifts for the given presentation. For a full even orthogonal target it also requires a reflection chart and `MixedAllReflection.Sign`, including a compatible component character and reflection integrals at the good places. Given [AllReflectionStatement](../CoTempered/MixedAllReflection.md), `LevelChart.ordered` produces the reflection clause of [OrderedChart](WordOrdered.md). For each twist and action on the residual packet, it passes those data together with the dual dimension identity, residual ECR2, constancy on fibres and signed Levi data to the comparison.

`WordDegree.of_levels` first handles parameters that are neither tempered nor co-tempered. Here the mixed input can use the pure range and the smaller word packets. It can supply either distinct good blocks with the whole tests or [level tests](WordLevels.md) with `LevelChart` at the target and along the specified residual paths. The first alternative gives `WordAt` directly. In the second, the induction catalogue supplies tower strings, and `wordAt_of_levels` uses the chart implication above. The ordered Levi statement and its lemmas, the reflection comparison and the index-two data remain inputs, as do the geometric and numerical tests.

## Choice of parabolic

The parabolic input can now use word packets for every parameter of the current group. Consider a non-tempered parameter outside `DistinctGood` for which co-temperedness holds or there is no positive presentation.

* If a self-dual block repeats, the catalogue gives pair removal and injectivity of duality. By [the repetition criterion](WordPairs.md) a positive presentation exists, so the parameter is co-tempered. It suffices to give one length-one presentation with marked coordinates. The coordinates give normalization.
* Without such a repetition it suffices to give one unmarked pair with the ordinary induction trace statement and a [coset model](WordCosets.md). The linked coset expansions give the required spanning model.

In either case `ParabolicAt.of_single` combines this choice with the same tower strings. These existential inputs allow the geometric calculation to be confined to a chosen pair at this step. The mixed level tests still quantify over every positive presentation of their target.
