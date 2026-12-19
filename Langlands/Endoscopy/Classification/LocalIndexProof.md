# Proof of the component-index comparison

`Langlands.Endoscopy.Classification.localIndex` proves [LocalIndexStatement](LocalIndexStatement.md) for any packet table satisfying `TrivialEndpoint`. Write $i_G$ for the index of the specified identity subgroup of local points, $d_G$ for `ECR.Kind.index`, and $c_G$ for the correction in [LocalIndex](LocalIndex.md). Thus $c_G=2$ at split $\mathrm O_0$ and $c_G=1$ elsewhere.

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3) describe $G^\circ$ in §1.2, p. 17. The reciprocal index occurs in (ECR1) and (ECR2) in §1.6, pp. 21–22, and in the intertwining distribution in §1.10, p. 31 (PDF `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The endpoint correction and change of matching coordinates are derived here from the two index conventions.

## Fixed tests

At split $\mathrm O_0$ all points equal the identity by `TrivialEndpoint`. The identity subgroup is therefore the whole group and has index one. In any other even orthogonal case the standard degree is positive since the rank-zero discriminant must be split. The field `components` gives the desired index there. In the other families `Points.connected` makes the identity subgroup the whole group. These cases give $d_G=c_G i_G$ in `component_eq`. The correction is always nonzero.

`reweight` inverts the relation and cancels $c_G$ to obtain $i_G^{-1}v=c_G(d_G^{-1}v)$ for any $v\in\mathbb C$. In `point_eq`, $v$ is the unchanged sum over packet occurrences with the pairing at $s+s_\psi$. The connected version specializes to $s=0$ on a connected test. Multiplying the two connected comparisons in order gives the factor $c_Hc_J$ on the endoscopic product. In `value_eq`, $v$ is the sum over residual packet occurrences, but the index still belongs to the ambient group $G$.

## Reindexing all matches

`scaleEquiv` multiplies a connected test by a nonzero scalar, with inverse multiplication by its reciprocal. The zero-extension condition is preserved. The connected value is linear under this change by `map_smul` for the actual character distribution and distributivity over the occurrence sum. In `principal_iff` the scalar is $c_G^{-1}$. It cancels the multiplier in the connected comparison while giving exactly the original matching relation in the new coordinates.

For the ordered pair take $z=c_G/(c_Hc_J)$ and change only the first test. Its tensor with the second test becomes $z$ times the original tensor. Its product value also acquires the factor $z$. Hence on the changed tests the subgroup product is $c_H c_J z=c_G$ times the original row product. `matches_iff` cancels this common scalar against an arbitrary right side $c_G t$. The change is bijective, so the argument applies to every matched pair in each direction without a spanning or existence assumption.

In (ECR2) take $t$ to be the row packet value, and in the supported part of (A-LIR) take it to be the row operator value. The ambient test and support hypothesis stay fixed. In the full-test part of (A-LIR) both sides acquire the same nonzero $c_G$. Packet compatibility is unchanged by the transfer conversion. Thus the three equivalences hold for the matching predicates defined by `Transfers.row`. The proof requires no homogeneity of the original matching predicates and makes no assertion that the character relations themselves hold.
