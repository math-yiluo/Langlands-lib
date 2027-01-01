# Case (4c) on the measured row system

`MixedMeasuredPowerStatement` is a conditional form of [AGIKMS §7.6, step (c), pp. 132–137](https://arxiv.org/abs/2410.13504v3). Fix the point system, a common field and geometric operators. The transfer at the chosen extension in the **point** system must be the table of the given atlas. The packet case, the component input and the conclusion use the [row system](../Classification/LocalAubertRange.md). This distinction puts the component correction on the endoscopic tensor exactly once.

The statement takes the connected and orthogonal cut comparison lemmas and the general implications in [`MixedImagePower.Lemmas`](MixedImagePower.md). It uses the common field comparison with the assigned Aubert family, its duality agreement, the rank-zero and Haar assumptions, reflections, the packet and component tempered inputs, the cuspidal trace and bounded indexed catalog conditions, packet coordinates, semisimplicity, determinants and the binary and trivial endpoint hypotheses.

For a power row and a chain satisfying `CaseC`, `MixedMeasuredPower.Models` requires a realization of that row's Jacquet operator. For each compatible system of labels and replacement pair it also specifies the Weil choices, smaller Levi operators, even orthogonal reflection data and the [ordinary and plane comparisons](MixedImageComparison.md) with the same duality. In good type it requires the following data at the component move of the catalog.

* [Measured ordered charts](MixedMeasuredGeometry.md) at each component, using the given atlas and the prescribed geometric operators. Descent can use a matching-equivalent family of Levi rows.
* [Distinct principal comparisons](MixedImageFamily.md) for each expansion of the specified block. The reverse comparisons concern the invariant image. The marked rows retain the forward hypotheses.

The conclusion is `StarPacketMixed` on this row system together with `c.X.D.Equation`. The former includes an occurrence over a strictly smaller parameter and transport of the equation back to the original one. The conditional statement leaves construction of the specified models and the general comparison lemmas to separate results. It assumes no co-temperedness of the mixed parameter.
