# Component indices at the split orthogonal endpoint

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3) use the identity component of the full group (§1.2, p. 17) and divide by the component index in (ECR1) and (ECR2) (§1.6, pp. 21–22) and in the intertwining distribution (§1.10, p. 31). This module gives an internal change of coordinates for using these formulas with the row convention of [LocalPackets](LocalPackets.md). It makes explicit how to interpret matching at the endpoint. The change of coordinates is derived here and is not a normalization asserted in the source.

## Subgroup indices

For a table `B`, write $d_G$ for `Kind.index` and $i_G$ for `B.pointIndex G`, the index of the specified open subgroup of local points. The realization hypothesis `B.TrivialEndpoint` requires the group of points at `Index.splitEven 0` to be a subsingleton, as for the isometries of a zero-dimensional quadratic space. Put

$$c_G=\begin{cases}2 & \text{at split }\mathrm O_0,\\1 & \text{otherwise.}\end{cases}$$

This is `B.correction G`. The intended equality is $d_G=c_G i_G$. In particular a degree-zero odd special orthogonal or unitary group still has $c_G=1$.

`pointDistribution` uses $i_G$ with the original occurrence sum and shifted component. Its value on a connected test at $s=0$ enters `PointECR1` and both factors of `pointProduct`. `PointECR2` uses this product on the ordered pair of matching tests and `pointDistribution` on the supported full test. In `Operators.pointValue` the index belongs to the ambient group even if the residual group is $\mathrm O_0$. `PointALIR` retains packet compatibility, the equality on all full tests and the comparison on supported matching tests.

## Matching in row coordinates

Start with transfer data `D` for the subgroup convention. `D.row` keeps the embeddings, characters, packet choices and GL extension. It changes the matching predicates as follows.

* In (ECR1) the row test $h$ matches a twisted GL test if the original relation matches $c_G^{-1}h$ to that GL test.
* In (ECR2) with ordered factors $H,J$, a row tensor $t$ matches $f$ if the original relation matches $c_G t/(c_Hc_J)$ to $f$. This is multiplication of the whole tensor, so its interpretation is independent of a choice of pure tensor presentation. The full test $f$ and its support condition stay fixed.

These factors compensate for replacing the individual subgroup indices by row indices. For example, if only one factor is $\mathrm O_0$ and the ambient group has positive degree, the input to the original matching relation is half the row tensor. `Operators.row` carries the inducing representations and operators over unchanged. Identifying the original matches with orbital integral equations for the chosen measures and embeddings remains an analytic input. No invariance of a matching relation under an unpaired rescaling is assumed.
