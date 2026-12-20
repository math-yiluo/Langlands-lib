# Exponential representatives for small orbit patches

`Langlands.Endoscopy.Tempered.OrbitPatchLiftStatement` is a local geometric lemma for the regular nilpotent comparison in [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3). It formulates the part of `OrbitPatch` that describes the set of points being integrated.

Work over a complete ultrametric nontrivially normed field of characteristic zero. Let the complete finite-dimensional normed space $Y$ embed by a continuous linear map $i$ into a complete normed algebra, and let $G$ be a topological group acting on $Y$. An exponential chart $e$ at the identity satisfies $\rho(e(m))=\exp(i(m))$ on its source for a monoid homomorphism $\rho$ into the algebra. Assume that on the orbit of $x$ the formula for $i(g\cdot x)$ is conjugation of $i(x)$ by $\rho(g)$, and $i(dm)=[i(x),i(m)]$ for a linear endomorphism $d$. Assume also that a function on $Y$ taking $x$ to the identity is continuous there and is a section of $g\mapsto g\cdot x$ on nearby orbit points.

Let $L,B\subseteq Y$ be compact open additive subgroups satisfying $d^{-1}(sB)=sL+\ker d$ for every nonzero scalar $s$. For any sequence $t_n$ of nonzero scalars tending to zero, eventually for all $g\in G$ one has

$$
g^{-1}\cdot x-x\in t_n B \quad\Longleftrightarrow\quad
\exists k\in e(t_n L),\quad k^{-1}\cdot x=g^{-1}\cdot x.
$$

In the application $B$ is the annihilator of $L$ for a self-dual pairing. The conclusion treats the set of orbit points independently of the Haar normalizations.
