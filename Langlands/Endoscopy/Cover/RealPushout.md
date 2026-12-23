# Changing the kernel in the real comparison

`Langlands.Endoscopy.Cover.RealPushoutStatement` is a topological extension lemma for the comparisons of Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.9, Proposition 2.9.3 and Corollaries 2.9.4–2.9.6, pp. 43–44. It separates recognition of the pushouts from construction of the comparison map.

Let $D$ and $R$ be topologically exact central extensions of a Hausdorff group $S$ by abelian kernels $U$ and $C$. The total groups $X,Y$ are Hausdorff topological groups, $Y$ is locally compact, and $C$ is a compact Hausdorff topological group. Given a continuous homomorphism $z:X\to Y$ over $S$ inducing a continuous injective homomorphism $p:U\to C$, `RealComparison` asserts the following conclusions.

* The comparison $z$ is injective, covers the identity and induces $p$ on the kernels.
* The pushout of $D$ along $p$ is isomorphic to $R$ as a topological extension by an isomorphism inducing $z$ on $X$.
* For every continuous $\chi:C\to\mu_n(\mathbb C)$ with positive $n$, the pushout of $D$ by $\chi p$ is isomorphic to the finite pushout of $R$ by $\chi$, compatibly with the maps from $X$.

The pushouts have the quotient topology. The theorem allows the discrete kernel $U=\pi_1(G)(\mathbb R)$ even when it is infinite. It requires no density or topological embedding hypothesis on $p$.
