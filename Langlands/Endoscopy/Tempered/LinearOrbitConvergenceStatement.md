# Orbital integrals from a linear subspace

`Langlands.Endoscopy.Tempered.LinearOrbitConvergenceStatement` specializes
`OrbitConvergenceStatement` to a linear action on a space mapping into the
ambient space. Let a locally compact second countable Hausdorff group $G$
act continuously on a locally compact second countable Hausdorff space $X$.
Fix $x\in X$ and a closed locally compact subgroup $P$ with $P\backslash G$
compact. Let $V$ be a finite-dimensional vector space with its module
topology over a nonarchimedean local field $F$.

Suppose $i:V\to X$ is a closed embedding and some neighborhood of a point
in $V$ maps into $Gx$. For each $p\in P$ assume there is a linear
automorphism $T$ of $V$ with $i(Tw)=p\cdot i(w)$ and
$\Delta_P(p)=|\det_F T|_F$, using `modularCharacter` and `distribHaarChar`.

Write $H=G_x$. Use Borel structures on $G,X,H,H\backslash G$ and assume
measurable multiplication on $H$. For two-sided Haar measures on $G$ and
$H$ and a compatible quotient measure $\nu$, every Schwartz–Bruhat function
$f$ on $X$ gives an integrable function $Hg\mapsto f(g^{-1}\cdot x)$ on
$H\backslash G$. The resulting orbital integrals define a distribution on
$X$.

This criterion derives from the cocompact subgroup argument and Haar
scaling. It applies to the study of regular nilpotent orbital terms in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189.
