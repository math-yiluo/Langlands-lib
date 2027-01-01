# Parahoric restriction and evaluated purification

The declarations in [ProjectorComparison.lean](ProjectorComparison.lean) are in `CuspidalInduction.ProjectorComparison`. They compare two constructions used in Martin H. Weissman's *Cuspidal representations of p-adic groups are compactly induced*, [version 70](https://github.com/MartyWeissman/compact-induction-theorem/blob/ed183e6459395ec3f0e37f6609702271bb9f9ec3/CI-induction-70.pdf), pp. 17–18, and [version 101](https://github.com/MartyWeissman/compact-induction-theorem/blob/b6864af6d2e85b08da536c91810216cee663d4c4/drafts/v101--CI-induction-101.pdf), pp. 13, 26–29.

## The retraction onto parahoric restriction

Let $K=UL\bar U$ have an Iwahori decomposition. Work over a field $k$ in which the relevant compact groups have invertible pro-order. On a smooth $K$-module $N$, put $T=e_Ue_{\bar U}$, $R=\operatorname{im}T$ and $A=T|_R$. Here $e_H$ denotes normalized averaging, and $c_K$ denotes the [pure projector](Projector.md) for this decomposition. The operator $A$ is invertible.

Let $P\le U$ and $Q\le\bar U$. Write $R'=\operatorname{im}(e_Pe_Q)$. For the subgroup comparison take $P=U\cap J$ and $Q=\bar U\cap J$ for a subgroup $J$ with the intersected decomposition. In [Smaller](Smaller.md) the forward map is $\alpha:R\to R'$, $v\mapsto e_Pe_{\bar U}v$. The two return maps from $R'$ to $R$ are

$$
\beta_{70}(w)=Te_Uw,\qquad \beta_{101}(w)=c_K e_Uw.
$$

The image assertion for the second map follows by testing on irreducible submodules. On a pure simple, [opposite averaging](Opposite.md) surjects onto the $U$-fixed space. On the other simples the pure projector vanishes. This proves `pureAverage` and gives `beta101`.

Since $T$ commutes with $c_K$ and $c_K$ fixes $R$, `compareBeta` gives $\beta_{70}=A\beta_{101}$. The earlier calculation gives $\beta_{70}\alpha=A^2$. By injectivity of $A$, `onePower` gives $\beta_{101}\alpha=A$. Thus `sameRetraction` and `split101` identify the natural left inverse of [the subgroup map](PassageMap.md) in Lemma 4.7 of version 70 and Lemma 3.6.1 of version 101,

$$
A^{-2}\beta_{70}=A^{-1}\beta_{101}.
$$

The inverse acts on $R$. No commutation of the two radical averages or idempotence of $T$ is required.

## Selection at a lower depth

Fix a [cut step](CutStep.md) on a smooth representation $V$, depths $0\le s<b$ and a point $x$. In the building application each index $i$ at $x$ records an old top facet $\tau_i$ incident to $x$ and a choice of apartment. Write $R_i$ for its old projection, $U_i,\bar U_i$ for the radical factors at the new level, and $C_i$ for the corresponding pure subspace of $V$. Let $P'_x$ denote the [purified projection](Purified.md).

For any simple submodule $M$ of the new local group in $V$, `incidence` says $R_i$ has a nonzero value on $M$ exactly when it acts identically there. The operator is central on restriction to the new local group. By `twoTests`,

$$
M\subseteq\operatorname{im} P'_x\iff
\exists i,\quad R_i|_M=1_M\quad\text{and}\quad
(e_{U_i}e_{\bar U_i})|_M\ne0.
$$

Both tests use the same index. In particular, the old incident facets are retained when the new cuts are made. The formula `evaluatedSum` is equation (9.1) expressed as

$$
\operatorname{im}P'_x
=\sum_i(\operatorname{im}R_i\cap C_i).
$$

Finally, `uniqueEvaluation` identifies any central projection on $V$ satisfying these tests with $P'_x$ by semisimplicity. This comparison concerns precisely the classes occurring in $V$. A class absent from $V$ contributes zero regardless of its membership in a universal system. Thus the result does not identify elements of the whole category center from a single evaluation.
