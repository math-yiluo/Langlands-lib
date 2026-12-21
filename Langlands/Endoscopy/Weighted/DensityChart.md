# Product coordinates for a unipotent orbital measure

Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–247, recalls the expression of a unipotent orbital measure in
terms of a density on a space of Lie algebra coordinates. The study of
the weights in §6, pp. 250–253 uses polynomial coordinates. For the
shift of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–195, `DensityChartStatement` gives a
way to use these two descriptions together. This file states the
measure conversion and defines its output as an `OrbitChart`. The
orbital measure formula and the estimates for the test are inputs.

## Data before conversion

Fix a radical orbit $R$ and write $N$ for its rational unipotent
radical. `DensityData` uses two sigma-finite measures $\nu,dx$ on $X$
and a sigma-finite measure $\tau$ on a standard Borel space $Z$.
The total masses of $\nu$ and $dx\otimes\tau$ agree, possibly at
infinity. On a measurable set $T$ of finite $dx$-measure the measure
$\nu$ has measurable density $d$ with countable range there. On $T$
this density is bounded by the finite volume of a measurable $K\subset Z$.
Either every singleton in $Z$ has measure zero or the density on $T$
is identically $\tau(K)$. The latter permits a trivial auxiliary space.

A measurable equivalence $e$ takes $dx\otimes\tau\otimes du$ on
$(X\times Z)\times N$ to additive Haar measure in a finite product of
the local field. Here $du$ is sigma-finite Haar measure. The Levi point
$\xi(x)$ is compatible with the central shift for $\nu$-almost every
$x$. There is a compact parameter space $Y$ with finite measure and
measurable opens. For shifts $b$ sufficiently near one in general
position, every $y$ and almost every $x,n$ in that order for $\nu,du$,
the test at $a(b)\xi(x)n$ vanishes for $x\notin T$. On $T$ its value
for each $z\in K$ is
$$
  1_W(e((x,z),n))\,\kappa(x)\,u(b,y,e((x,z),n)).
$$
Here $W$ is nonempty compact, $\kappa$ is measurable and bounded on
$T$, and $u$ is locally constant at every $(1,y,w)$ with $w\in W$.
The support condition concerns the radical variable after the change
of variables.

## Output

`DensityChartStatement` asserts existence of `DensityData.Coordinates`.
For a joint measure $\pi$ on pairs $(x,(x',z))$ with the two indicated
marginals, membership of $x$ in $T$ agrees almost surely with membership
of $(x',z)$ in a set $B$, and on this part $x=x'$. The map
$((x,(x',z)),n)\mapsto e((x',z),n)$ takes $\pi\otimes du$ to additive
Haar measure. In these coordinates the new coefficient at $w$ is
$1_B(x',z)\kappa(x')$ where $e^{-1}(w)=((x',z),n)$. It is measurable
and bounded on $W$. Compatibility and the chart support equality hold
with respect to $\pi$. `Coordinates.chart` uses the first projection
for both the Levi point and the test and the second for the coordinates.
Its polynomial list is empty, so the degree bound can be chosen before
installing the extremal vectors by `OrbitChart.relist`.

The construction uses `DensitySectionStatement`. Sigma-finiteness of
$\pi$ follows from that of the first marginal. The second marginal,
multiplied by $du$, gives the coordinate measure. On $T$ the section
set of the construction lies in $T\times K$, so the prescribed test
equality applies. Outside $T$ both sides vanish. The same inclusion
bounds the new coefficient by the maximum of zero and a bound for
$\kappa$ on $T$. This is a derivation of the statement, without a Lean
proof here.
