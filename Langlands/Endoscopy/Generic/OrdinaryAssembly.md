# Ordinary Lie transfer from open target charts

`OrdinaryAssemblyStatement` supplies the integral hypotheses in
`OrdinaryKernelStatement` for ordinary transfer. This is a conditional
reduction of the Lie algebra matching step for the test used in AGIKMS,
Appendix D.3, pp. 183–185.

Work over a nonarchimedean local field $F$ of characteristic zero with
algebraic closure $K$, both in `Type`. Fix an ordinary context $C$ with
source $G$, its quasi-split form $S$, and target $H$. Require the map
of cocharacters to carry the coroots of $H$ to coroots of $S$ with the
corresponding root pairings (`CarriesRoots`), and require `OrdinaryGeometry`
for the rows, images and relative factors of $D$.

Assume the following data and results.

* The kernels $P,Q$ for a common unitary additive character satisfy
  `IsKernel`. Assume ordinary kernel comparison for $D$ and identity
  comparison for $Q$ on $H$.
* Assume `OrbitalHoweStatement` and `OrbitalBoundStatement` for small
  fields. For each regular $x$ on $H$, assume that $v\mapsto Q.\mathrm{iHat}(x,v)$
  is bounded on compact subsets of the Lie algebra, including singular points.
* Choose rational Cartan transversals on both groups and measured charts
  over the same parameter space $\Omega$ with measurable open sets. Require
  `OrdinaryAtlas` for the row map $p$ and these charts. Assume that
  $w\mapsto p(w).y$ is continuous and that each target branch has open
  region and continuous parameter map on that region.

Then there is a quotient map $c$ on $\mathfrak h(F)$ with fibres exactly
the stable conjugacy classes. The map $w\mapsto c(p(w).y)$ is an open
embedding, and `OrdinaryIntegrals` holds with this $c$, the given kernels,
row map and parameter measure. In particular the change of variables works
for every choice of reverse transversals. The statement assumes the
measured atlas and the indicated analytic and comparison inputs.
