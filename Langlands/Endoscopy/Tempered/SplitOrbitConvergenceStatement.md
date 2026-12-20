# Principal orbital distributions in split types B and C

`Langlands.Endoscopy.SplitBC.SplitOrbitConvergenceStatement` concerns
$G=\mathrm{Sp}_{2n}(F)$ or $\mathrm{SO}_{2n+1}(F)$ in the split matrix
model, with $F$ a p-adic field (`PadicField.{0} p`) equipped with supplied
`TopologicalData`. Let $\mathfrak g$ be `lieSpace` and take
$$
Y=\sum_{j\in\mathrm{Fin}(n)} c_j\,\mathrm{negativeSimple}_j,
\qquad c_j\in F^\times.
$$
Write $H$ for its stabilizer under conjugation. Use Borel structures on
$\mathfrak g,G,H,H\backslash G$ and assume measurable multiplication on
$H$. Fix two-sided Haar measures on $G$ and $H$, and a compatible quotient
measure $\nu$ on $H\backslash G$.

For every Schwartz–Bruhat test $f$ on $\mathfrak g$ the function
$Hg\mapsto f(g^{-1}Yg)$ is integrable with respect to $\nu$. There exists
a distribution on $\mathfrak g$ taking $f$ to the integral of this function.

This is a derived convergence result for the regular nilpotent orbital
terms in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. The relevant linear subspace for the cocompact subgroup
criterion is the strictly lower triangular part of $\mathfrak g$.
