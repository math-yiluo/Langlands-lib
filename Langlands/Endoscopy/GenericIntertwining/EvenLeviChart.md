# Reading the chart data from even orthogonal Levi parameters

`EvenLeviChartStatement` specializes the inputs to `EvenChartParameterStatement` to the four p-adic Levi parameter predicates. This is an internal step in the scalar comparison for AGIKMS v3, §1.7 and Appendix A.6, Lemma A.6.1. The archimedean treatment is separate.

For both the special and the full even orthogonal group the theorem takes the given general linear correspondence, the standard weight space parameters and the inducing model in the corresponding Levi predicate. For block flags it also takes the residual packet and its identification with the residual group. Each case yields `EvenBlocks.ChartData` on the original weight spaces, with the original orientation.

The reason for this specialization is the distinction between the flag cuts and the chart cuts. With a wing the chart uses the finished cuts. Without a wing the ordinary block case retains the original intervals and the residual packet. A full orthogonal block with a split final plane uses the two contragredient characters of that plane at the positive and negative final axis and has zero-dimensional weight zero. The statement uses these characters as standard weight spaces and asserts no general linear occurrence for the plane.
