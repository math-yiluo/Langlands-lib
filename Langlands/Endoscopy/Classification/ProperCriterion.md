# A p-adic criterion for a proper packet with prescribed transfers

This is a derived comparison for the proper inductions of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §§1.6 and 1.10](https://arxiv.org/abs/2410.13504v3). Fix the operators, the original table and its transfer data, and a presentation $p$ with a positive number of blocks. Write $H$ for the trace of its chosen section of the component map.

`SectionLevels` requires the [finite coset tests](ProperLevel.md) against $p$ for every positive presentation, including $p$ itself. `SectionTransfer` asks for two comparisons. A principal match with connected test $h$ must have twisted value $H([s_\psi],h)$. For each representative $s$ and supported test $f$, each matching ordered pair must have product value $H([s+s_\psi],f)$. The transfer choice can depend on the representative. No existence of matches or comparison on all finite sums of tensors is included.

For a common marked packet `ProperModel.levels` follows by choosing a compact open level in the identity subgroup and using necessity of the coset tests. `ProperModel.transfer_iff` uses the all-test distribution formula of [ProperSections](ProperSections.md) to identify `SectionTransfer` with the two character relations for that packet. Therefore this condition is independent of the positive reference when a common model exists. `properPacket_iff` combines these implications given a construction of the common model and its supported values from the levels.

`LocalSystem.proper_criterion` supplies this construction under the hypotheses of [ProperCharts](ProperCharts.md) on ordered lifts and their lemmas, good reflections, the pure range and smaller packets, component claims below the degree, strings and the charts at the key. The charts include a rational position for one positive presentation and the residual paths in the even orthogonal case. The operator theorem gives the action laws and signed pairs. Normalization and the smaller unitarity results give unitarizability through `proper_ind_unitary`. Contraction at the rational position gives finite generation in that presentation, which can differ from $p$. Applying `ProperModel.exists_of_levels` now gives both equivalences.

* A common unitary marked model exists exactly when `SectionLevels` holds.
* A proper packet for $H$ satisfying both character relations exists exactly when `SectionLevels` and `SectionTransfer` hold.

The theorem leaves the finite tests and transfer comparisons open. The packets on ordered factors are still those supplied by the original transfer data. The theorem gives no identification with the preassigned target entry and makes no assertion about presentations of length zero.
