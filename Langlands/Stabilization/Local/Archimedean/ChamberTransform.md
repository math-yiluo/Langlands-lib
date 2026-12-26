# Chamber inversion on real height spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.8, pp. 1078–1079, define a compact rational character by an integral over
$\mathcal A_{\tilde R}$ for each elliptic inducing distribution on $\tilde R$.
This module treats the analytic part of Proposition (i) for a scalar spectral
function $J$. In the application, $J(\nu,t)$ is the rational weighted character
on the induction to $\tilde M$ of the distribution twisted by $\nu+2\pi i t$,
evaluated on the chosen compact $K$-finite test. Inner products identify
vectors with covectors. The real measures $dt$ and $dX$ are Euclidean volume,
Fourier dual for the character $u\mapsto e^{2\pi i u}$.

`shiftedHeight` uses `WeightedReal.heightCoefficient` to form
$$
 H_\nu(X)=e^{-\langle\nu,X\rangle}
     \int J(\nu,t)e^{-2\pi i\langle t,X\rangle}\,dt.
$$
With the smooth partition $w_P$ of IX.5.8 and VIII.1.1,
`chamberTransform` is $\sum_P w_P(X)H_{\nu_P}(X)$ and `compactTransform`
is its integral in $X$. The index $P$ runs over the chambers for $\tilde R$
in the ambient group. `Chamber.IsPartition` includes the translated chamber
support condition. Weyl compatibility of partitions across inducing data is
unnecessary for this single height space.

`Deep` uses a threshold $b_P$ on all scalar products with the positive roots
of $P$. The restricted roots represent positive coroot rays. Fixed positive
changes of scale can be absorbed by increasing the threshold for finitely many
roots. `ChamberEstimates` makes the analytic inputs explicit.

* Between any two deep shifts $\nu,\mu$ in the same chamber, `AnalyticShift`
  requires an $L^1(dt)$-valued holomorphic extension along
  $\nu+z(\mu-\nu)$ on a connected open set containing 0 and 1. The imaginary
  displacement translates $t$ by $(\operatorname{Im} z)(\mu-\nu)/(2\pi)$.
* On each deep slice the spectral function agrees almost everywhere with a
  Schwartz function.
* For each deep $\nu$ there is an exponential type $B$ such that for each
  positive chamber direction $d$ some $C$ satisfies
  $\int |J(\nu+sd,t)|\,dt\le C e^{s B\|d\|}$ for all $s\ge0$.

The last condition controls motion to infinity beyond estimates on fixed
vertical strips. The module assumes these properties and does not derive them
from intertwining operators. `ChamberTransformStatement` gives independence
of each $H_{\nu_P}$, of the chamber sum and of its integral from the deep
shifts, and smoothness, compact support and integrability of the chamber sum.
Independence of the inducing presentation and the Paley–Wiener realization in
Proposition (ii) are separate questions.
