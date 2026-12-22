# One incident orbit along a square ray

`Langlands.Endoscopy.Tempered.RaySectionStatement` provides the eventual
incidence used by `SectionSlicesStatement` in the regular orbital comparison
of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, p. 189.

Let $Y$ be a topological space with a module structure over a topological
field $F$ with continuous scalar multiplication. A topological group $G$
acts continuously and commutes with scalars. Fix a family $X_i\in Y$, a
point $x$, and $u=s^2$ for $s\in F^\times$. Assume $u(t\cdot x)=x$ for
some $t\in G$. An invariant map $\chi:Y\to B$ to a topological space has
fibers carried into fibers by $u$. Suppose $\chi(u^n X_i)=b_n$ for all
$n,i$, with $b_n\to\chi(x)$. For large $n$, assume every point of the fiber
over $b_n$ is $u^n(g^{-1}\cdot X_i)$ for some $i,g$.

Let $\eta:B\to Y$ be a section near $\chi(x)$, continuous at that point,
with $\eta(\chi(x))=x$. Assume that each $y$ sufficiently close to $x$ is
conjugate to $\eta(\chi(y))$. Then $\eta(b_n)\to x$ and there is one fixed
$j$ such that for all sufficiently large $n$,
$\eta(b_n)=u^n(g_n^{-1}\cdot X_j)$ for some $g_n\in G$.
