# Almost compact functions in a nonarchimedean chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.4, printed pp. 943–944 (PDF pp. 383–384), recall the space
$C^\infty_{ac}$ before (6) and extend a map by decomposing functions by
height. This module gives the test space and the underlying decomposition.

Take a Hausdorff, locally compact, totally disconnected group $G$. In group
coordinates on a twisted space, a `HeightChart` gives a height
$h(g)=o+H(g)$ with a locally constant homomorphism $H$ to an additive
abelian group $A$. The open subgroup `kernel` is $\ker H$. `cut` multiplies
by $b(h(g))$, `compactCut` performs this on Schwartz–Bruhat functions,
and `point` is the characteristic function of a singleton in $A$.

`HeightChart.ac` consists of functions $f:G\to\mathbf C$ bi-invariant by
some compact open subgroup for which each $1_{h=y} f$ is a Schwartz–Bruhat
function. `includeTest` is the inclusion of compact tests using a common
left and right level. `slice` gives the compact component at $y$.

`HeightChart.AlmostCompactStatement` has three parts.

* For a function with the stated bi-invariance, the slice condition is
  equivalent to the requirement that $(b\circ h) f$ be Schwartz–Bruhat for
  every finitely supported $b$.
* All height multipliers, even with infinite support, preserve the space.
  For each $f$ one compact open subgroup works for every multiplier.
* Given compact tests $F_y$ with one common level, there is a unique almost
  compact function whose slice at each $y$ is $1_{h=y} F_y$. This version
  allows $F_y$ to have values outside the specified slice, as needed when
  choosing representatives of orbital classes.
