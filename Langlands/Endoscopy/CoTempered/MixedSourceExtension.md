# The ordinary sum for an index-two group

`MixedSourceExtensionStatement` is an internal comparison for the source of [AGIKMS §7.6, step (c), pp. 132–136](https://arxiv.org/abs/2410.13504v3). It relates the [index-two Aubert complex](../Classification/LocalIndexTwoAubert.md) to the [ordered charts](../Classification/AubertCharts.md) at component zero. It uses the inner distribution on the full group, even when the restriction of an irreducible representation is reducible.

Fix a packet key, models, ordered cuts and a relabeling by packet rows. Assume the model on this group is the one from an [extension chart](../Classification/LocalOrthogonalAubert.md). Identify the standard labels bijectively with subsets of the ordered roots of this chart. Require the following compatibility.

* At each label the split rank equals the central exponent $z$ plus the number of removed roots.
* Passing to the other orientation acts on the removed roots by the permutation of the extension chart.
* The ordinary parabolic, Levi and radical are precisely those of the complex at the corresponding subset.

Then the selected component distribution agrees with the alternating sum of induced Jacquet characters on the prescribed tests. The outside involution also takes each cut to its mate in the sense of [conjugate cuts](MixedSourceConjugation.md). These two conclusions give the trace and orientation inputs of the [charted comparison](MixedSourceCharted.md). No identity on the outer coset is asserted.
