# Connected tests for the residual endoscopic product

This is a linearity step in applying AGIKMS, arXiv:2410.13504v3, §1.6,
pp. 22–23, to the residual factor in the product calculation of Lemma 6.3.1,
pp. 106–107. Remark D.2.2 on p. 182 uses tests on the identity component
and divides full character sums by the component index.

For a parameter \(P\) and its supplied packet \(R\), `packetAtZero`
represents the functional `ECR.Spectrum.distribution P R 0` on the full
Schwartz–Bruhat space. In additive notation the argument of the pairing is
the class of \(0+s_\psi\). The coefficient in front of the sum is the inverse
of the group index specified in the catalog. In particular each of the
two endoscopic groups contributes its own index. Evaluating on the full
test underlying a `ConnectedTest` gives `connectedValue`.

For the two local groups \(L,R\) of the ordered split,
`connectedPair L R` is the product of their open identity subgroups.
`pairExtension` transports a test on \(Z\) along the isomorphism
\(\delta:Z\to L^\circ\times R^\circ\) and extends it by zero to
\(L\times R\). Its direction on functions is composition with
\(\delta^{-1}\) on the open subgroup. The tensor of the two `packetAtZero`
distributions acts on this extended test.

`ResidualFactorTransferStatement` takes linear functionals \(F_\gamma\)
and \(G_\gamma\) on the full source and target test spaces. For supported
source tests matching a target test under the chosen ECR2 embedding, assume
the corresponding functionals have equal values. In the orbital application
these are the source sums with transfer factors and the stable target sums.
The hypothesis specifies the consequence of the matching relation needed
here. It does not assert the existence of matches.

Given `ResidualMatch` for \(f,z\), the conclusion supplies one test on
\(Z\). Its extension has all the required \(G_\gamma\)-values for the
source `cosetTest` of \(f\), and its tensor distribution value is \(z\).
The reduction uses that the target sum of tensors in each match vanishes
outside the product of the two identity components. Take the same linear
combination as on the source, restrict to that closed subgroup and pull
back along \(\delta\). Extending by zero recovers the combination. Linearity
gives the orbital equalities, and evaluation of a tensor distribution on a
pure tensor gives the two factors in `ECR.Endoscopic.value`. This also
accounts for empty sums. The module states this implication.
