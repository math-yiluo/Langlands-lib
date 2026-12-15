# Representatives at the source of a Hecke correspondence

This is a group-theoretic reindexing of the supported orbits of `HarrisKottwitzTripleOrbitCount`. Let $U,V$ be the levels away from and at the distinguished prime. Write $a,b$ for the two test representatives. In ordinary group coordinates the away label is $a=g_{\mathrm{unop}}^{-1}$ for the opposite group element $g$. The lemma `mem_inverseOpposite_heckeLevel` identifies the source level in these coordinates with $W=U\cap aUa^{-1}$.

A `HeckeOrbitRepresentative` is a pair $(x,y)$ satisfying
$$
xaU=\gamma xU,\qquad y^{-1}\delta\theta(y)\in VbV.
$$
Suppose $\theta(V)\subseteq V$ and $\Lambda$ is a subgroup of the product of the ordinary and twisted centralizers. The map `toLevelOrbits` sends a pair to its class modulo $\Lambda$ on the left and $U\times V$ on the right. It lands on the support because both tests are indicators, invariant under these translations.

The map is surjective. In fact, if $x^{-1}\gamma x=k a l$ with $k,l\in U$, replacing $x$ by $xk$ gives a solution of the away equation. If both $x$ and $xu$ solve it with $u\in U$, put $s(x)=a^{-1}x^{-1}\gamma x$. Then $a^{-1}ua=s(x)u s(xu)^{-1}\in U$. This gives uniqueness modulo $W$. Applying the same argument after left translation by the centralizer proves `toLevelOrbits_eq_iff`. Its equivalence relation uses $\Lambda$ on the left and $W\times V$ on the right.
