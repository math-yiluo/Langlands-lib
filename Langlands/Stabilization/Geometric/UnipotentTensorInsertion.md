# Inserting finite factors into geometric tests

The calculation concerns the product coordinates in Arthur, *A stable trace formula I*, §7 (7.3)–(7.4) and §10, pp. 139–140. It extends the evaluation of unit tensors in `Ordinary.RealizedUnits` to arbitrary added local factors for the purpose of evaluating unipotent distributions.

`LocalLabels.inserted` multiplies the point evaluations of the inserted finite blocks, with infinite places contributing one. When the original set contains every infinite place, `points_insert` computes the value of the enlarged tensor on unrestricted points. On pure tensors the proof splits the product over the larger set, keeping the joint infinite block and all original finite factors. Linearity in the original tensor gives the general formula.

For `eval_insert` the original and enlarged geometric tests must be realized by restriction of the specified tensors, and the added test must realize the indicated finite product. The point calculation gives agreement with the zero extended tensor on `originalDomain`. The result of `UnipotentHeightWindow` then gives the product formula on any extended index with unipotent enlarged part, without requiring the inserted factors to vanish at other heights.

`TargetLevels.toLevels_insert` carries the insertion through the block maps of the auxiliary extension. This follows by applying the tensor product map to pure tensors and separating the coordinates according to membership in the original block set. Local matching is a separate condition on the chosen factors.
