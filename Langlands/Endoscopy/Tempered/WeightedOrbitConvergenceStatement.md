# Orbital integrals from a weighted linear subspace

`Langlands.Endoscopy.Tempered.WeightedOrbitConvergenceStatement` specializes
`OrbitConvergenceStatement` to a linear action on a space mapping into the
ambient space. Let a locally compact second countable Hausdorff group $G$
act continuously on a locally compact second countable Hausdorff space $X$.
Fix $x\in X$ and a closed locally compact subgroup $P$ with $P\backslash G$
compact. Let $V$ be a finite-dimensional vector space with its module
topology over a nonarchimedean local field $F$.

Suppose $i:V\to X$ is a closed embedding. Let $w:V\to\mathbb R_{\ge 0}$ be
continuous and positive at a point with a neighborhood mapping into $Gx$. For each $p\in P$ assume there is a linear
automorphism $T$ of $V$ with $i(Tz)=p\cdot i(z)$ and
$$\Delta_P(p)w(z)=|\det_F T|_F\, w(Tz)$$
for every $z$, using `modularCharacter` and `distribHaarChar`. This allows
the weight to vanish on part of the parameter space.

Write $H=G_x$. Use Borel structures on $G,X,H,H\backslash G$ and assume
measurable multiplication on $H$. For two-sided Haar measures on $G$ and
$H$ and a compatible quotient measure $\nu$, every Schwartz–Bruhat function
$f$ on $X$ gives an integrable function $Hg\mapsto f(g^{-1}\cdot x)$ on
$H\backslash G$. The resulting orbital integrals define a distribution on
$X$.

This criterion derives from the cocompact subgroup argument and Haar
scaling with a continuous density. It is motivated by the comparison
of regular and lower nilpotent orbital terms in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189.
