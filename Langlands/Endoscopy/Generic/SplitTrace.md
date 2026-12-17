# Connected character sums for the endoscopic product

This is a finite-sum consequence of ECR2 in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, §1.6, pp. 21–23. It gives the
distribution comparison needed to apply the argument of D.3 to the
two factors in the proof of Corollary D.1.3 on pp. 180–181.

`ConnectedLabels` describes the map from full packet occurrences to
connected labels, with their pairings related by restriction along the
map $q$ on component groups. The label set itself indexes the connected
family. `Reads` imposes the character restriction formula of
`RestrictsAt` on a particular connected test. In the even orthogonal
case this uses the component index two. In the convention of Remark
1.6.2 the connected character is evaluated on the average under the
outer involution. This equality of evaluations is a hypothesis.

For a connected sign representing $q(x)$, choose endoscopic data with
two factor packets. Assume all three Arthur signs vanish. Suppose the
original test $f$ matches a sum of $n$ tensor products $h_m$ of tests
on the two factors, with ECR2 for this size of sum. This is
`Parabolic.TensorRelation`, which uses `ECR2Statement` for $n=1$ and
requires the relation on sums explicitly for other sizes. In particular
it includes the zero sum if $n=0$.

Write $\theta_i$ for the connected character evaluations at $f$, and
$\alpha_{mj}$ and $\beta_{mk}$ for the evaluations on the factors of
$h_m$. Given `Reads` for these evaluations, `SplitTraceStatement` gives

$$
\sum_{j,k}\sum_m \alpha_{mj}\beta_{mk}
=\sum_i\eta_i(x)\theta_i.
$$

The left side expands the stable values on tensor products. The right
side groups the weighted distribution at the original sign over the
connected labels. The statement does not require a genericity property
of any of the three packets.
