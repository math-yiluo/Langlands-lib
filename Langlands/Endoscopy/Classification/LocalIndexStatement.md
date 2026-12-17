# Comparison with the actual component index

`Langlands.Endoscopy.Classification.LocalIndexStatement` is a change of coordinates for [LocalIndex](LocalIndex.md). It concerns the coefficients in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.2 p. 17, (ECR1) and (ECR2) on pp. 21–22 and (A-LIR) on p. 31. The comparison is derived from the definitions of the two normalizations. It is conditional on `B.TrivialEndpoint` for the same table `B` throughout.

For each group $G$ write $c_G=2$ at split $\mathrm O_0$ and $c_G=1$ elsewhere. The statement first relates the indices by $d_G=c_G i_G$ in $\mathbb C$, where $d_G$ is the family index and $i_G$ is the subgroup index. On fixed tests the following multipliers convert the row values to the subgroup values.

| Subgroup value | Row value | Multiplier |
| --- | --- | --- |
| `pointDistribution` | `Spectrum.distribution` | $c_G$ |
| `pointDistribution` at zero on a connected test | `Spectrum.connectedValue` | $c_G$ |
| `pointProduct` | `Endoscopic.value` for ordered factors $H,J$ | $c_H c_J$ |
| `Operators.pointValue` | `Operators.value` | $c_G$ for the ambient group |

For the same parameters and packets, the statement also gives the three equivalences

* `D.PointECR1 x ↔ D.row.ECR1 x`,
* `D.PointECR2 x ↔ D.row.ECR2 x`,
* `R.PointALIR x ↔ R.row.ALIR x`.

Here `D` is arbitrary subgroup transfer data, and `R` consists of operators for those data. On a connected test `D.row` invokes the original matching relation at $c_G^{-1}h$. On a tensor it invokes the original relation at $(c_G/(c_H c_J))t$. Thus the left sides use the original matches without any restriction on their behavior under scaling. The right sides can be used in the packet predicates with row normalization. These equivalences preserve all supported matches as well as the full-test part of (A-LIR). They do not imply the same conclusions with unmodified matching on both sides.
