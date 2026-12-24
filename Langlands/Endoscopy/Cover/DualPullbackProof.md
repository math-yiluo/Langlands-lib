# Topological exactness and character fibers of the evaluation pullback

`dualPullbackExact` proves `DualPullbackStatement`. The application is the dualization in T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.2, (2.2.1) and Proposition 2.2.2, p. 13 (`kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`). The intended map $d$ is the negative differential.

The defining equations are closed by continuity of each evaluation on the dual and each character $L(k)$ on the base. Their intersection is therefore a closed subgroup of a locally compact product. The projection is closed since the second factor is compact. Being continuous and surjective, this makes it a quotient map and hence an open map by the topological group property. The continuous injection of the dual of $Z$ is a closed embedding by compactness. The algebraic exactness is part of `dualPullbackExtension`.

For the character assertion, `character_descent` treats a topological short exact sequence with abelian base $S$. When two continuous complex characters agree on the kernel their ratio factors algebraically through the projection by `MonoidHom.liftOfSurjective`, and the factor is continuous by the quotient topology. Surjectivity gives uniqueness. Conversely, an inflated character is trivial on the kernel. Here evaluation at $a$ on a kernel element $(1,\kappa\circ d)$ gives $\kappa(d(a))$. Thus the characters in that fiber have precisely the form

$$\psi(s,\lambda)=\lambda(a)\chi(s),\qquad \chi:S\to\mathbb C^\times\text{ continuous and multiplicative}.$$

The circle values in this identity use `Circle.toUnits`.
