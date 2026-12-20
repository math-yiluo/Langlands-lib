# Principal Levi signs in cut coordinates

`PrincipalCuts.SignStatement` is the finite calculation for Xu, *On
Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N)
and SO(N)*, Canad. J. Math. 69 (2017), Appendix A, pp. 946–950,
(A.2), Proposition A.1 (A.3) and the description of the relevant double
cosets after Proposition A.4 (`xu-2017-moeglin-parametrization-pdf`,
SHA-256 `ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`).
The coordinates below specialize that calculation to the principal
classical embeddings. They are an internal description of the finite
indices. Identifying them with the parabolics and embeddings in a given
transfer datum is a separate geometric comparison.

## Indices

Write $N$ for the standard degree. A cut $j$ is a break after $j+1$
coordinates. Stable cuts are preserved by reversal, and `rank` counts
their orbits using the smaller representative of each. This is the
exponent used by `GLComparison.cuts`. A `middle` break is a fixed point
of reversal. It occurs only for positive even degree $2n$ and then lies
after coordinate $n$.

The following conventions explain the Weyl labels in `weyl`. In Xu's
notation they model $W_H\backslash W_{G^\theta}(H,M)/W_{M^\theta}$,
where $G$ in the formula denotes the ambient general linear group. In
Lean the argument `G : Index Q` labels the **classical** group.

* For odd special orthogonal and symplectic groups both ambient folded
  and classical Weyl groups are the full signed permutation group. For
  unitary groups the two dual general linear factors are exchanged with
  contragredience, and both Weyl groups in the comparison are the full
  symmetric group on $N$ letters. The stable cut gives a single label.
* For positive even orthogonal degree the classical dual Weyl group is
  the even signed subgroup. Without a middle break the central block
  permits an odd sign change in the ambient Levi Weyl group, leaving
  one double coset. With the break the Levi permutes coordinates in
  the paired blocks and there are two parities. For the split form both
  are relevant. For the nonsplit form the last coordinate of the
  classical fixed torus is zero in additive coordinates. The middle
  break leaves no zero central block, so the corresponding torus is not
  contained in that fixed torus for either parity. This is the relevance
  condition on p. 950. Degree zero has just the empty cut.

In the split even case the two families of maximal isotropic extensions
usually give different standard parabolics. If the flag already contains
a space of dimension $n-1$, its stabilizer in $\mathrm{SO}_{2n}$ preserves
both extensions. This is `merged`, detected by a cut just before the
middle or by $n=1$, when the zero space is automatic. `project` then
removes the middle break and records the unique label `false`. The
shorter flag has a residual split $\mathrm{SO}_2$ and `splitRank` adds
one for its split center. In all other cases `project` retains the cut
and parity, and `splitRank` counts just the cut orbits. `standard`
selects the resulting normal forms inside all pairs of cuts and Booleans.

## Weighted identity

The first conclusion asserts that all relevant images are standard. The
second tests the signed multiplicities against **every** complex function
on labels. An indicator gives (A.3) at an individual standard parabolic.
For a merged flag of rank $r$ before the extra central direction, the
three contributions are $(-1)^r+2(-1)^{r+1}=(-1)^{r+1}$. This includes
the split rank-one torus. The formula contains no packet multiplicity
or full orthogonal component index.
