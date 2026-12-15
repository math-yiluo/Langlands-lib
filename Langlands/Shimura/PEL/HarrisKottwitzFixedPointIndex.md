# From geometric fixed points to regular triple classes

Fix the prime-to-$p$ level $U$ and write $J$ for its image in the ordinary
away group under inverse opposition. The transporter for the label $g$ is
$\operatorname{op}(g^{-1})$. Assume the regular away test is nonzero throughout
$JgJ$. For a finite Hecke combination, `awayHeckeCombinationTest_eq_of_mem`
shows that it suffices to check the combined coefficient at $g$. Indeed, right
multiplication preserves the quotient point and left multiplication fixes the
level Hecke element. This accounts for labels in the same double coset.

With the division, smallness, place and hyperspecial hypotheses of
`traitRegularIndex`, the function `fixedPointRegularIndex` starts with a
geometric fixed point, uses `IntegralRepresentation.traitVirtualTuple`, and
chooses an away frame representing its level. The framed Frobenius belongs to
$JgJ$, so that the support hypothesis applies. The primitive period construction
of `HarrisKottwitzTraitIndex` supplies `traitPrimitive_admissible`. The pair
`fixedPointCMData` retains the triple with this admissibility proof and the
equality identifying its away component. Its admissibility gives the index.
`fixedPointRegularIndex_eq_iff` tests equality to this index by equivalence of
the representative triple with the resulting CM triple.

In particular the representative has away component conjugate to the framed
Frobenius. Its matching property and `traitLocalWeight_character` give
`fixedPointRegularIndex_character`, identifying the embedded normalized local
weight with the complex trace at the rational component. Distributing the
normalization and embedding by `traitFixedPointSum_eq_localWeight` and applying
this identity pointwise gives `fixedPointSum_eq_regularIndex`. This identity
uses a `finsum` over the geometric fixed points. It makes no assertion about
finiteness or the number of points in each class.
