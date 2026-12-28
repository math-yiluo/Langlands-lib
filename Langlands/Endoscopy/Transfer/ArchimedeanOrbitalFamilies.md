# Smoothness from families of orbital integrands

`Archimedean.OrbitalFamiliesStatement` is an internal criterion for
the smoothness hypotheses of [the branch image theorem](ArchimedeanSmoothBranches.md).
It uses the full stabilizer and the extension by zero for a character
nontrivial on that stabilizer from [Orbital](Orbital.md).

## A common quotient for each summand

Let $A$ be a second countable locally compact Hausdorff group with a
real smooth manifold structure. Fix a twisting automorphism $\theta$,
a character $\chi$, a function $f$ on $A$, and a family of points
$x_r$ with full stabilizer quotient measures for a common Haar measure
$dz$ on $A$. Write $B_r$ for the weighted orbit function at $x_r$.
When the character descends, its value on the class of $z$ is
$\chi(z) f(z^{-1}x_r\theta(z))$. Otherwise $B_r=0$.

At row $j$ consider the sum over a finite set $R_j$ of
$c(j,r)\int B_r$. Use the parameter $p$, center $t$, finite branch
labels $s$, labeling map $\sigma$, and weight $a$ of `SmoothValues`.
On the branch $\sigma(j)=i$ near $t$, `OrbitalFamilies` requires
bijections $\rho_j:R_i\to R_j$. For each $r\in R_i$ choose a fixed
closed subgroup $H$ with compatible subgroup and quotient measures,
a compact $K\subset H\backslash A$, a continuous complex function
$b$ on $A$ and a smooth complex function $k$ on $Q\times A$,
where $Q$ is parameter space. For each nearby row on this branch,
require a measure-preserving measurable isomorphism $e_j$ from
$H\backslash A$ to the quotient for $\rho_j(r)$ with

$$
  c(j,\rho_j(r)) B_{\rho_j(r)}(e_j(Hz))
    = a(j)b(z)k(p(j),z).
$$

This product must vanish for $Hz\notin K$. The condition is on
integrands. The kernel need not descend for parameters away from the
branch, and the weight $a$ may vanish.

## Smooth values and matching

The first conclusion is `SmoothValues` for the sums. To see the
origin of the criterion, take a continuous compactly supported
function $\beta$ on $A$ whose integral on each coset in $K$ is one.
The quotient integral formula gives the branch summand as $a(j)$
times the value at $p(j)$ of

$$
 u\longmapsto \int_A \beta(z)b(z)k(u,z)\,dz .
$$

This function is smooth by `contMDiff_boundarylessWeightedIntegral`,
applied on the compact support of $\beta$. Summation over $R_i$
gives the desired smooth representative.

The second conclusion applies the first to the actual
[stable sums](Archimedean.md) for all auxiliary tests with unit
coefficients, and to the [transfer sum](ArchimedeanMatching.md)
for one source test with its full raw coefficients, including the
discriminant quotient. The enumerations, identifications and kernels
may differ between the two sides. The labels and weights agree.
Assuming the center, coverage and independence conditions, coherent
auxiliary measures, central averaging, stable interpolation and the
branch image theorem, this gives `Germ` for the specified transversals.
The conclusion gives one auxiliary test on a neighborhood. It leaves
verification of the family conditions for a datum and matching at
other parameters separate.
