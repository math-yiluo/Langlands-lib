# A single packet comparison for the two marked lists

`MixedImageChartsStatement` is a conditional reduction of the scalar inputs in [AGIKMS §7.6, step (c), pp. 132–136](https://arxiv.org/abs/2410.13504v3). It combines [charted GL rows](MixedAllCharts.md) with the [comparison using averaged source tests](MixedImageFactors.md).

Fix a case (4c) chain, its replacement pair, the map of component labels, an Aubert family and one expansion of the chain. Let $s_1$ be the preimage of the component of the marked flip. Assume the following.

* The two sides are [aligned](MixedAllAlign.md), with the indicated packet bounds, swaps and co-tempered negative singleton. The family satisfies `Assigned` and `Star`. The common models satisfy `ModelsAt` and the ordered transfers satisfy [the geometric hypotheses](MixedAllCommon.md) at every label.
* The charted change of key is available. `Results` gives the GL row, sign, shape and degree statements, the common transfer reduction and its lemmas, and the projected factor, matching transport and comparison results.
* `Data` supplies the GL row context with the correct lift, the identification of infinitesimal classes with its duality and block conditions, common parity of the old blocks and the GL block, and Weil models with trivial Deligne action, the prescribed constituent at $\rho$ and the indicated mixed Arthur block of lengths $d-1,2$.
* For **one** hatted split of the expansion give the positive charts of its whole list at $0$ and its list omitting the last entry at $s_1$. At each of these two labels give projected matching at the positive source and one principal matching pair with nonzero connected packet value at the positive target.
* The duality acts identically with sign one at degree zero. At other labels supply `Listed` for each positive side of nonzero degree and for each negative side of nonzero degree whose target is not co-tempered. This requires projected matching at the source and a charted list of positive dimensions with the target degree, common parity and either tempered entries or a single mixed shape with tempered complement.

Then there is one packet comparison with the specified label map, duality and signs. For **every** expansion of the chain it supplies [the two positive factor inputs](MixedBranch.md) for every hatted split. Its negative scalar is one at $0$ and the singleton sign `MixedCross.sign` of the exchanged GL block at $s_1$. The hypotheses allow mixed entries on either side of other labels.
