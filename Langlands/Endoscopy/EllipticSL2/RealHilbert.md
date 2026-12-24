# Smooth descent along the real Hilbert map

For the elliptic torus of Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, Example 3.37, let $d$ be a real nonsquare and write
$E=\mathbb R[\eta]$, $\eta^2=d$. Let $T$ be the norm-one ellipse.
The map $h:E^\times\to T$ sends $y$ to $y/\bar y$.
`RealSheets.smoothUnits_hilbertMap_iff` proves that a complex function $g$
on $T$ is a smooth test function exactly when $g\circ h$ is smooth on
$E^\times$. This is a coordinate argument for the change of test functions
between the torus and a scalar extension.

`unitDomain` is the open subset of the real coordinate plane where the
quadratic norm is nonzero. `smoothUnits` consists of functions represented
there by a smooth complex-valued function of the two coordinates. It places
no support condition on $E^\times$. The torus is compact, so every function
on it has compact support.

* To pull a smooth test back, compose its ambient smooth representative with
  `hilbertPlane`, the coordinate expression $y^2/N(y)$. The denominator is
  nonzero throughout `unitDomain`.
* For descent, take any $z_0\in T$ and choose $x$ with $h(x)=z_0$. The
  real affine map `hilbertLift` sends $z$ to $y=x+z\bar x$. At $z_0$ it has
  value $2x$, so it stays in the unit domain on an open neighbourhood. On the
  ellipse $z\bar z=1$ gives $z\bar y=y$, hence $h(y)=z$ there. Composing a
  smooth representative of $g\circ h$ with this lift gives an ambient smooth
  extension of $g$ near $z_0$. The local test criterion `mem_tests_iff_local`
  then proves membership in `torusTests`.
