# Connected trace transfer on finite tensor sums

`Langlands.Endoscopy.Generic.splitTrace` proves
[`SplitTraceStatement`](SplitTrace.md). It isolates the comparison of
character sums used in the endoscopic step of AGIKMS, Corollary D.1.3
(pp. 180–181). The product and the component indices come from (ECR2)
and Remark 1.6.2 in §1.6 (pp. 21–23). The extension to a matching sum of
tensors is an explicit hypothesis in [`TensorRelation`](../ECR/ParabolicDescent.md).

Let $s$ be the given connected sign whose image in the full component
quotient is $q(x)$. Apply [`connectedDistribution`](ConnectedDistribution.md)
to the original packet, with the connected labels as occurrences. The
compatibility of the pairings, the vanishing Arthur sign and the `Reads`
hypothesis at $f$ give the required support and the identity

$$
D_P(s,f)=\sum_{i\in I}\eta_i(x)\theta_i.
$$

For each tensor $h_m$, apply the identity-element part of the same theorem
to the two factor packets, using their vanishing Arthur signs and their
`Reads` hypotheses at the respective tests. Each restriction formula
already accounts for the component index in the normalized distribution.
Thus `Endoscopic.value` on $h_m$ is

$$
\left(\sum_{j\in J}\alpha_{mj}\right)
\left(\sum_{k\in K}\beta_{mk}\right)
=\sum_{(j,k)\in J\times K}\alpha_{mj}\beta_{mk}.
$$

Lean first interchanges the sum over $J\times K$ with the sum over $m$.
It then uses `Fintype.sum_prod_type` and `Finset.sum_mul_sum` for the
termwise equality above. Finally,
[`TensorRelation.apply`](../ECR/ParabolicDescentProof.md) identifies the
sum of `Endoscopic.value` with $D_P(s,f)$ using support and matching.
At length one it applies ECR2 to $h_0$. At every other length it uses
matching for the entire sum. In particular, at length zero the empty sum
is zero and the assumed relation forces $D_P(s,f)=0$.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
