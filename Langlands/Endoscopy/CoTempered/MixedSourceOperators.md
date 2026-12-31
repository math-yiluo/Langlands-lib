# Using the packet operator at the mixed source

The source comparisons for [AGIKMS §7.6, step (c), pp. 132–136](https://arxiv.org/abs/2410.13504v3) use the same duality for different changes of key. `MixedSourceOperatorsStatement` uses the [geometric operators](../Classification/LocalOrthogonalAubert.md) of the packet table to obtain both the [charted comparison](MixedAllCharts.md) and its refinement with [local partners](MixedAllMatching.md).

Fix the change-of-key theorem, a row context and a pair of charts of one matching datum. Use common field and group universes, and take the specified duality to be the duality of the geometric operators over the field of the matching datum. At the source key choose ordered cuts at zero with a relabeling by the packet rows. `OperatorLabels` gives the comparison of parabolics in either of two cases.

* For a group of kind other than full even orthogonal use the operator's [connected chart](MixedSourceConnected.md). Identify standard labels with subsets of simple roots, preserving the rank and all three subgroups in rational coordinates.
* For a positive-degree full even orthogonal group use its [index-two chart](MixedSourceExtension.md). Match the labels with removed roots, respecting the split rank, outside action and three subgroups. In this case also give [standard rational coordinates](MixedSourceStandard.md) for the ordinary cuts.

Assume the stable group is connected reductive. For each row pair, choose twisted cuts for its specified change of key and require the [rational ray conditions](MixedSourceGeometry.md). Then the charts supply the principal Levi comparisons for the chosen duality. For any marking, local partners on the same matching datum give `AtKeys` as well. The full orthogonal endpoint of degree zero is outside the two cases.
