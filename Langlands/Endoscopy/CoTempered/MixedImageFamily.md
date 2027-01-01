# A comparison from distinct geometric rows

`MixedImageFamilyStatement` is an internal criterion for the mixed comparison in [AGIKMS §7.6, step (c), pp. 132–136](https://arxiv.org/abs/2410.13504v3). It applies [projected transfer and detection](MixedImageOperators.md) to the [family comparison](MixedImageCharts.md).

Fix case (4c), its replacement pair $P$, the component map $T$ and an expansion $E$. Assume good type for the original added block, the common field realization of the tensor catalog with its designated lines, the weight comparison with the assigned Aubert family $U$, alignment and `U.Star`. Assume the geometric operators induce $U.J$, the degree-zero law, the common model and transfer geometry conditions, and the identification of the mixed matrix of $E$ with the $(d-1,2)$ Arthur block. The results used as premises are listed in `MixedImageFamily.Lemmas` and the charted key change statement.

`AtKeys` records rational charts for a list on two keys with the given geometric operators. It requires the second countability and regularity hypotheses, operator labels, rational cuts and rays, the symmetry realizing the component choice and the [local descent data](MixedSourceMatching.md) on the invariant image. Only a marked pair requires a forward cover and involutive rational twist.

`DistinctRows` asks for a common row context with the given lift. For every hatted family of the fixed expansion it requires marked charts for the positive sides at zero and at the inverse image of the flip component. These use the whole list and the list with its last entry deleted, respectively. For [other pairs](MixedAllDistinct.md) it requires unmarked charts on some enumeration of the source blocks in the field model. This omits repetitions of either marked source, degree zero and unmarked negative sides with co-tempered target.

Then there is one comparison from $P.y$ to $P.x$ with component map $T.\mathrm{move}$ and duality and sign from $U.J$. For every expansion of this chain there are `MixedBranch.Factors` for that same comparison. The criterion leaves the geometric realizations and descent hypotheses explicit.
