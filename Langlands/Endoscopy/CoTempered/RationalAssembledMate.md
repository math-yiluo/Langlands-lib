# Opposite induction on arbitrary finite-length Levi coefficients

This is a derived comparison for the full index-two models of AGIKMS,
Appendix B, §§B.2–B.5. Let $R,Q$ be the parabolics with standard and
opposite connected charts respectively. The representative of the
other component belongs to the common Levi. Use matching terminal
coordinates for the ambient group and Levi, the representative of the
longest relative cell, a compatible action on the face, equality of
its two root permutations with the terminal permutations, compatibility
of the standard Levi projection and conjugation in the ambient chart,
as specified in `OppositeChart.assembledMate`.

Write $D_G,D_M$ for the full functors assembled from the signed
terminal quotients. For every finite-length smooth Levi coefficient
$A$, `assembledMate` gives a natural isomorphism

$$
 D_G(i_Q A) \simeq \chi_z \otimes i_R(D_M A).
$$

Here $z$ is `rationalExteriorSign` of the given face action and
$\chi_z$ is the sign character on the quotient of order two.
The comparison uses the full terminal actions on both sides.
Naturality in $A$ includes every full coefficient map. There is no
irreducibility, single-rank or nonzero condition on $A$.

The Levi basis has cardinality equal to the retained subset in the
ambient chart. Thus every Levi rank index lies within the bound of
`rationalFullRankInductionIso`, even when that block is zero.
`ambientIndex` retains its numerical value. `oppositeRestrictionRank`
shows that opposite induction lands in the corresponding ambient block.
At each index use rational Aubert exactness and the face length formula,
then transport the fixed-rank natural isomorphism along
`restrictionRank_iff_chart`. The exterior character is independent of
the index. Consequently `Matches.assembledInduction` glues these
isomorphisms with the same twist for every block.
