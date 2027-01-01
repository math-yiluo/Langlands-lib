# Ordered comparisons from source measurements

`MixedMeasuredSourceStatement` supplies the ordered charts used in the mixed auxiliary comparison of [AGIKMS, §7.6, pp. 132–136, with the normalization of §5.4, pp. 102–103](https://arxiv.org/abs/2410.13504v3). It is an internal reduction to measurements and descent on the source key $P.y$.

Use the component map of `MixedAllMove.Data` from $P.y$ to $P.x$ and the field realization of a tensor catalog whose exchange gives the block permutation. Assume the packet bound and packet input, standard range, packet coordinates and `WeilChoices` at the target group. The local transfer table equals the row normalization of the given atlas $Q$. On the underlying table $D$ assume `MixedMeasuredIndex.Fixed`, meaning that the ordered groups and twisting characters determine the chosen embedding. Also assume the trivial endpoint, complete reducibility, and the index, alignment and range statements.

At each source component $s$ take ordered cuts $Z$ with `MixedMeasuredSource.Source`.

* Use measured group rows on $Z$, atlas coverage of the source choice, and the square-root discriminant normalization of the measured scale. Specify the ambient rational coordinate, both principal factor entries on the actual side orbits and the reference motions on these three coordinates.
* Use the component cuts on all three groups, the relabeling of the Weyl rows, inner kinds and measured Levi rows. The unshifted descent is `MixedMeasuredGeometry.CommonRows`, which allows a matching-equivalent family on supported tests. The translated weight descent uses the given cuts.

For every $s$ there are cuts at both $P.x$ and $P.y$ satisfying `MixedMeasuredGeometry.Charts` at the corresponding components. In particular one need not provide a second measured group chart or separate product tests. The assertion does not assume temperance of either mixed key.
