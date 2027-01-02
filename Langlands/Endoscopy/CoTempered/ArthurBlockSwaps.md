# Testing one transposition per repeated block

`ArthurBlockSwapsStatement` reduces the GL permutation input in the maximal reduction of AGIKMS §6.2 to regular comparisons for a smaller set of operators. It applies to presentations with at least two blocks on selected packet stages, with the same family of regular lines as in `ArthurChartCuts`.

For each such stage choose a merged GL induction, with closed parabolic and locally compact nonarchimedean group. The conditions on this choice depend on the block labels.

* For each label occurring at least twice, choose **one** pair of distinct positions with that label. `SwapComparisonAt` requires a lift, a normalized operator with extension, a regular line, the calibrated subgroup data for each residual occurrence, and the untwisted row model of this transposition in the outside-first order. Different labels may use different product charts. The tests concern the actual operator on the full induction.
* If the labels are all distinct, identify each inducing space linearly with the tensor product of the merged GL Levi space and the residual model. This case requires no regular permutation comparison or row model.

The conclusion is `ChosenPermutations`, including faithful coordinates for descent and normalized operators for every label-preserving permutation. This reduction uses the normalizer group action on packet stages. An arbitrary abstract `Presentation` need not send multiplication of permutations to multiplication of its representatives.
