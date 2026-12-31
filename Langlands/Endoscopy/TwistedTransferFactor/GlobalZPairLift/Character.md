# Extending a character through an endomorphism

This is an internal topological lemma for the norm argument. Write the target $\mathbb C^\times$ additively. Let $P$ be a continuous endomorphism of a Hausdorff $\sigma$-compact abelian group $X$ with closed image, $K$ a compact subgroup with a continuous homomorphic retraction from $X$, and $d:X\to Y$ a continuous homomorphism to a discrete group. Suppose a continuous endomorphism $r$ satisfies
$$
 x-Prx\in K\qquad(x\in \operatorname{im}P\cap\ker d).
$$
For any continuous character $f$ vanishing on $\ker P$, `continuous_factor_character` produces a continuous $u$ on $X$ with $uP=f$.

First, `factor_character` descends to the image and uses divisibility of $\mathbb C^\times$ and Baer's criterion to obtain an algebraic $t$ on $X$ with $tP=f$. On $H=K\cap\operatorname{im}P$ it is continuous. Indeed, $P^{-1}K$ is closed and hence $\sigma$-compact, and the restricted map onto the compact Hausdorff group $H$ is open by the topological group open mapping theorem. The composite with $t$ is continuous there. `compact_part` extends this restriction of $t$ to $K$ by `Stabilization.Local.CompactExtension.extend` and then to $X$ by retraction, giving a continuous character $a$.

Now $b=a+(f-aP)r$ is continuous and $b(x)=t(x)$ on $\operatorname{im}P\cap\ker d$ since $a$ and $t$ agree on $x-Prx$. Consequently $f-bP$ kills $\ker(dP)$. A second application of `factor_character` writes $f-bP=z dP$ for a character $z$ of $Y$. Discreteness gives continuity of $z$, so $u=zd+b$ works on all of $X$.
