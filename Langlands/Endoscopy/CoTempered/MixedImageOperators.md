# Projected matching and detection from charted operators

`MixedImageOperatorsStatement` gives sufficient conditions for the transfer inputs of the [mixed scalar comparison](MixedImageCharts.md) in [AGIKMS §7.6, step (c), pp. 132–136](https://arxiv.org/abs/2410.13504v3). This is an internal reduction using the [principal image criterion](MixedPrincipalImage.md).

Fix two packet keys $a,b$ for the same group, with charts identifying both principal matchings with one rational matching datum $M$. Assume the chart and component trace statements, the charted change of keys theorem, and the second countability hypotheses for both pairs of groups. Use geometric operators inducing the given duality. Assume the connected reductive condition on the stable group, the [operator labels and rational rays](MixedSourceOperators.md) for the ordered cuts at zero, and regular Haar measure on the group at $a$.

On the stable side give a permutation $\tau$ of the retained rows and a symmetry inducing the chosen component action in the chart at $a$. Assume coherence, the central and torus measure conditions, compatible orbit parameters and the [reverse descent condition](MixedSourceMatching.md) with coefficients grouped modulo geometric conjugacy and $\tau$. For marked data also assume the forward cover.

* The ordered cuts provide `MixedAllCharts.Charted` for $a,b$.
* At $a$ the component average preserves packet character values, and every averaged connected test has a matching twisted GL test. This gives `MixedImageFactors.Projected`.
* If marked, every admissible twisted GL test at $b$ has a connected partner. If the rational twist is also involutive and the transfer identity `D.ECR1 b` holds, some matching pair at $b$ has nonzero connected value.

Only the last assertion needs involutivity and the character identity. The hypotheses leave the choices of charts, cuts, local descents and symmetry explicit.
