# Multiplicativity of the alternating operator on tensor classes

`InitialProductSumStatement` derives a product rule for the unadjusted alternating operator. The application is to the Levi tensor in the duality argument of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. The rule treats a product decomposition as input.

Let $G,H,K$ be locally compact nonarchimedean groups in universe $g$, with $G,H$ second countable and $G$ Hausdorff, totally disconnected and $\sigma$-compact. Use smooth complex representations in universe $\max(g,r)$. For each group take a family `InitialProduct.Family` of semidirect decompositions $P_I=M_I\ltimes U_I$ indexed by subsets of a finite set. Each $U_I$ is closed and the normalized functors satisfy `ParabolicFiniteLength` (finite length and exactness on finite-length sequences). Assume all left quotients by the $P_I$ for $G,H$ are compact.

Suppose $e:K\simeq G\times H$ is a topological group isomorphism. `Splits` requires a bijection $I\mapsto (J,T)$ of the index sets of subsets, with $|I|=|J|+|T|$, under which $e$ identifies each of $P_I,M_I,U_I$ with the product of its two counterparts. Write $A\boxtimes_e B$ for pullback of the external tensor by $e$, and $D$ for each family's sum of normalized induction after Jacquet restriction with coefficients $(-1)^{|I|}$.

For finite-length $A,A'$ on $G$ and $B,B'$ on $H$, assume $D_G[A]=m[A']$ and $D_H[B]=n[B']$ with $m,n\in\mathbb Z$. Then both tensors below have finite length and in the finite-length Grothendieck group of $K$ one has

$$D_K[A\boxtimes_e B]=mn[A'\boxtimes_e B'].$$
