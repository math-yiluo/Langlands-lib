# A conjugation density over the ground field

`Langlands.Endoscopy.Tempered.RelativeDensityStatement` is a derived criterion
for orbital integrals in the setting of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It allows matrix entries in a finite extension
while the measure scaling uses determinants over the ground field.

Let $F$ be a nonarchimedean local field, $E/F$ a finite extension equipped with
a ring topology and $t:E\to F$ a continuous $F$-linear map. Let $L$ be an
$F$-subspace of square matrices over $E$ closed under commutators. For a
family of $E$-subspaces $W_i$ of the finite coordinate space indexed by
integers, put $U_a=\sum_{i\ge a}W_i$. Let $R_k$ be `relativeStep W L k`, the
$F$-subspace of $z\in L$ satisfying $zU_a\subseteq U_{a+k}$ for all $a$.
Use the induced topologies.

Assume $R_k$ is the left annihilator of $R_{1-k}$ for $t(\operatorname{tr}(zy))$
for every $k$. Suppose $x\in R_2$ and every element of each $R_k$ with $k>0$
is $[x,y]$ for some $y\in R_{k-2}$. Then every element of $R_2$ is $[x,y]$
for some $y\in R_0$ and `HasRelativeDensity` holds at $x$.
More precisely, there is a continuous nonnegative $w$ on $R_2$ with $w(x)>0$
such that whenever conjugation by a single matrix unit induces $F$-linear
automorphisms $A,S,T$ of $R_{-1},R_0,R_2$ respectively, one has
$$
 |\det S|_F w(z)=|\det T|_F w(Tz)\qquad(z\in R_2).
$$
Here the absolute values are additive Haar scaling factors.
