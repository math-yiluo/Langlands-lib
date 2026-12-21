# Quotienting a central cover by a lifted normal subgroup

The diagram in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Construction 2.3.3, p. 21, and the implication (1) to (2) of Proposition 2.4.2, p. 26, share a quotient step. `SplitQuotientStatement` isolates this step for topological group extensions.

Write the two exact rows as

$$1\longrightarrow K\longrightarrow A\xrightarrow{d}H\longrightarrow1,
\qquad 1\longrightarrow U\xrightarrow{j}H\xrightarrow{r}G\longrightarrow1.$$

Here $K$ is central in $A$. Suppose $i:U\to A$ lifts $j$, so $di=j$, with normal image. `SplitQuotient i` is $Q=A/i(U)$. The map `splitProjection` sends $[a]$ to $r(d(a))$. The kernel of this map is canonically $K$, since $i(U)$ meets $K$ trivially and each $a$ above $j(u)$ can be multiplied by $i(u)^{-1}$ to lie in $K$. These algebraic assertions are part of `splitQuotientExtension`.

Assume both rows are topologically short exact, with kernel inclusions closed embeddings and projections open quotient maps. Assume that $A$ is a locally compact Hausdorff topological group, $H$ is Hausdorff, $K$ is compact, and $i$ is continuous. The statement asserts that $Q$ is a locally compact Hausdorff topological group, that its extension of $G$ by $K$ is central and topologically short exact, and that `recoverCover`,

$$A\longrightarrow Q\times_G H,\qquad a\longmapsto([a],d(a)),$$

is bijective and an open quotient map, hence an isomorphism of topological groups.

In Construction 2.3.3 the two middle groups model the semidirect products with the covered and ordinary torus. The lifted relation has torus coordinate given by the inverse of the splitting. In Proposition 2.4.2 the relation subgroup is the image of the simply connected cover on rational points. A splitting trivial on the kernel of the simply connected map factors through this image. The assertion here takes a normal lift as input and concerns the common quotient argument. Source `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
