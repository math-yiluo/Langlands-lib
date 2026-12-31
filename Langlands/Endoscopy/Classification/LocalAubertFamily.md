# The full tempered parameter as one Arthur row

For the GL step of AGIKMS Theorem 5.4.1, `StarFieldModels.parameterFamily` uses the transported tempered parameter of a swap as a family indexed by `Fin 1`. Its sole member can be reducible. `originalPresentation` verifies the trace formula by cancelling the two inverse Weil maps. `swappedPresentation` uses the same maps and interchanges the two special linear arguments. The equality of classes on the target is the defining equation of the swap.

Suppose the packet table presents the target key. Under the identification of infinitesimal classes on each block, `parameterFamily_classes` computes the sum of the infinitesimal multisets of this family. The proof uses `BlockModels.constituents_original` to compute the diagonal restriction from the full block presentation, then distributes the class map over the multiset sum. This retains all multiplicities.

`parameterFamily_sign` assumes `MixedAllWeights.Comparison`, whose class equivalence also intertwines duality. Applying `DualPairs.pairCount_map` in the ordinary and quadratic cases gives equality of `MixedCross.sign` with the packet's `InfinitesimalData.beta`.
