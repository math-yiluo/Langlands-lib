# Averaging on the rational unipotent radical

Let $F$ be a nonarchimedean local field and $G$ a connected reductive
$F$-group. Write $U\xrightarrow{r}P\xrightarrow{j}G$ for the unipotent
radical and parabolic inclusions. We use the subgroup
$$N=\operatorname{im}\big(U(F)\xrightarrow{(j\circ r)(F)}G(F)\big)$$
with $G(F)$ carrying `rationalPointTopology F G.X`. Let $k$ be any field
in which $p=\operatorname{char}(\kappa_F)$ is a unit. This condition
concerns the residue field, so it applies in both equal and mixed
characteristic.

`isAveragingCover_radical` gives an averaging cover of $N$ indexed by
`CompactSubgroupIn N`, all compact subgroups of $G(F)$ contained in $N$.
For a smooth representation $\rho$ of $G(F)$ over $k$, `radicalAverage`
is the normalized average over such a subgroup. It operates on the
original space of $\rho$.

* `mk_radical_eq_zero_iff` detects vanishing in `Jacquet.Coinvariants ρ N`
  by the vanishing of one of these averages.
* `forall_mk_radical_eq_zero_iff` gives the equivalence for all vectors in
  a finite set using a single subgroup.
* `radicalAverage_eq_zero_of_le` preserves vanishing under enlargement
  inside this family.

## Proof and origin

The affineness and smoothness of $G$ give the hypotheses of
`rationalPoint_isTopologicalGroup`. By `compactCover_radical` the family
covers $N$, is directed, and consists of pro-$p$ groups. Apply
`Compact.InvertibleProOrder.of_isProPSubgroup` to the unit $p$ in $k$ at
each index. This gives all the hypotheses of `DirectedAverage`, so its
criteria and persistence theorem apply directly.

The rational setting is that of Henniart–Vignéras, *Representations of a
reductive p-adic group in characteristic distinct from p*, §4, pp. 14–15,
especially unnormalized parabolic functors on p. 15
(`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`).
The criteria are the above application of the directed generalization of
Vignéras, *Représentations ℓ-modulaires d'un groupe réductif p-adique avec
ℓ ≠ p* (1996), I.4.10(a), printed p. 34 (PDF p. 52,
`provided-74667a7cddb3bdafff85f01c658605ce7d929f6da73950d79457c46bcd761dd4`,
SHA-256 `4d2daeee16515f994dfb04157915179b55b30d5bf2f874a16f13e7cb6fa7d657`).
