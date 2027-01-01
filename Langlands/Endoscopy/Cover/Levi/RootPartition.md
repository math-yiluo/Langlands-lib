# A twisted Levi and its complementary roots

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), §2 p. 1235, opening of §6 and Lemma 6.1.1
pp. 1277–1278, and the notation before Fact 6.1.7 pp. 1279–1280
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

`IsTwistedLevi i` uses a closed inclusion $i:M\to G$ of connected reductive
$F$-groups. Over some extension $E/F$ the actual map $i_E$ factors as
$M_E\to P\to G_E$, where $P$ is parabolic and the first map exhibits a
Levi factor. Here `IsParabolicSubgroup` uses containment of a Borel over
an algebraic closure and `IsRationalLeviSubgroup` requires multiplication
with the geometric unipotent radical to be an isomorphism of schemes over
$E$. Only the inclusion must be defined over $F$. The parabolic may be
defined over a larger field, as is needed even for maximal tori. No
separability or finiteness hypothesis is placed on $E/F$.

`LeviRootPartitionStatement` makes explicit the root inclusion and signed
decomposition implicit in the notation $R(S,G/M)$ of §6.1. It asserts
that a maximal $F$-torus $j:S\to M$ is maximal in $G$. For every extension
$K/F$ splitting $S$, it gives the inclusion of `rootFinset K j` in
`rootFinset K (j ≫ i)`. Both sets use nonzero weights on the respective
Lie algebras in the common lattice $X^*(S_K)$. The smaller Lie algebra
embeds by the differential of the closed inclusion. The set difference
`leviComplement K i j` is stable under the action of $\operatorname{Aut}(K/F)$
and under negation and excludes zero. The statement gives an equivalence

$$
 R(S,M)\sqcup R(S,G/M)\simeq R(S,G)
$$

preserving both actions and the actual characters. It uses
`CoverDatum.ofRoots` on the internal and full sets and
`CoverDatum.ofRootSet` on the difference. `CoverDatum.IsPartition`
puts the internal set first. Empty summands are allowed.

These algebraic assertions work over arbitrary fields. In the notation
of §2 one takes $K=F_s$ for the absolute action or uses a finite Galois
splitting field for the finite action. The splitting field and the field
witnessing the Levi property are independent. This statement concerns
the partition before taking Weyl orbits.
