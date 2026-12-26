# The signed comparison in a rational opposite chart

`OppositeChart.fullMate` specializes `rationalFullRankInductionIso` to
the rational models for the comparison in AGIKMS v3, Appendix B.2–B.5.
The result is a derived full-group comparison. Let $R$ denote the
standard parabolic and $Q$ its opposite in these coordinates. The common
full Levi $M$ contains the distinguished involution. Suppose the nonzero
smooth coefficient $A$ restricts to the connected Levi with finite
length and Aubert rank $t$. Its restriction may be reducible.

Let $C$ and $W$ be the ambient and Levi terminal extensions with matching
rational families. Write $d_G,d_M$ for the numbers of simple roots in
their respective charts. The `FullComparison` includes the isomorphism

$$
C_{d_G-t}(i_Q A) \simeq \chi_z\otimes i_R(W_{d_M-t} A)
$$

and the rank of $i_Q A$ on restriction. Here $z$ is `rationalExteriorSign`
for the chosen representative of the longest coset and its face action.
It is the sign of the permutation on the complement of the embedded Levi
roots. Thus $\chi_z$ is trivial on the connected subgroup and takes value
$z$ on the other component.

The construction assumes `RationalAubertExactStatement`, a compatible
`rationalFaceAction`, agreement of both root permutations with the
terminal actions, compatibility on the standard Levi, and agreement of
the outer automorphism in the ambient chart with component conjugation.
The bound $t\leq d_M$ follows from `rank_le`. `rationalAubertFace_length`
and `rationalAubertFace_exists` give the length hypothesis for the
comparison. The auxiliary `component` evaluates the resulting natural
isomorphism at $A$, using `restrictionRank_iff_chart` to place $A$ in
its domain. Finally `oppositeComparison` supplies the ambient restriction
rank. The resulting isomorphism still includes the character, so applying
it to a prescribed extension of a summand requires accounting for that
same character.
