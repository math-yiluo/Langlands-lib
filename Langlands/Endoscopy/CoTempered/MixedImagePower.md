# The mixed scalar step on an assigned Aubert family

`MixedImagePowerStatement` gives a sufficient criterion for [AGIKMS §7.6, step (c), pp. 132–137](https://arxiv.org/abs/2410.13504v3), in case (4c) of Lemma 7.2.3. It uses the [field coordinates](MixedOrderField.md), [projected comparison](MixedImageScope.md) and [two inner presentations](MixedImageComparison.md). The smaller Levi and both inner presentations use the given common field. The Jacquet calculation uses the occurrence condition of [the bounded pair induction](PairOccurrence/MixedBounded.md).

Fix the local system, ambient group, common field, assigned Aubert family $U$, tensor catalog and geometric operators. Assume the implications in `MixedImagePower.Lemmas`. The hypotheses include the field and weight comparison, `U.Star`, identification of $U.J$ with the geometric duality, the conditions at degree zero, regularity and reflections, packet and component-tempered input, cuspidal traces, indexed bounded lines and closure under the indicated swaps, packet coordinates, semisimplicity, ordinary determinants and the binary inputs.

For a packet case $c$, row labels and power row $H$, and a chain $C$ in case (4c), `MixedImagePower.Models` requires Jacquet data realizing $H.T.jac$. For every coordinate system compatible with the row and catalog and every associated replacement pair it requires the following.

* The Weil choices and [smaller Levi operators](MixedPowerModels.md) are given, together with the reflection chart and sign law when the smaller group is even orthogonal.
* In good type the catalog move admits ordered cuts with charts at all components. For each expansion with the specified $(d-1,2)$ block, assume the [distinct geometric rows](MixedImageFamily.md) on the invariant image.
* The ordinary and split-plane data of `MixedImageComparison.Comparisons` are available in a scope on $H.T$ with duality $U.J$.

Then `StarPacketMixed` holds for $c.X$ and the original scalar datum satisfies `Equation`. The criterion requires the geometric and representation-theoretic inputs above. It does not assume an expansion exists.
