# The spectral coefficient of rational theta

`RhoSpectrumStatement` gives the separation and linear extension steps of the
lemma in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.5.7, printed pp. 1074–1077 (PDF pp. 514–517), especially (1) and (6).

Here $D$ models the tempered distributions on the Levi with trivial split central
character, including the dual measure factor. Write $R:G\to M$ for the constant
term on invariant tests and $I(d,m)(t)$ for evaluation of the twist of $d$ on $m$.
This pairing is bilinear and Schwartz in $t$. The real inner product space $E$
parametrizes the imaginary axis by $\lambda=2\pi i\langle t,\cdot\rangle$.
We work with a subspace $U$ of **functions on this axis**, each of temperate
growth in the sense of Mathlib, including polynomial bounds for every derivative.
This models restriction of the coefficients of IX.5.4 to the axis, where (5)
gives even bounded derivatives. We make no assertion about continuation away
from the axis or identification of meromorphic functions by restriction.

`rhoPairing` is the linear map on $U\otimes_{\mathbb C}D$ with values in
Schwartz functions that sends $u\otimes d$ to $t\mapsto u(t)I(d,m)(t)$.
Its construction by the universal property makes it independent of the tensor
expansion. On constant terms `rhoHeights` takes its Fourier transform
$$
(v,g,X)\longmapsto\int_E e^{-2\pi i\langle t,X\rangle}
  \operatorname{rhoPairing}(Rg,v)(t)\,dt .
$$
This agrees with `WeightedReal.heightCoefficient` in the integral formula.

The first conclusion is injectivity in $v$, or (6). It uses separation of
$D$ by untwisted evaluations, the ability to undo a twist by changing the Levi
test, and simultaneous interpolation on constant terms for each finite family
in $D$ on a dense set of twists. This last hypothesis isolates the consequence
of IX.5.6 needed here. The dense set may depend on the family.

Let $\Theta(d,g,X)$ be linear in $d$, representing the height pairing with
$\theta^{\mathrm{rat}}(g)$. Assume that for each member $d$ of a spanning set
there is a coefficient $u\in U$ giving (1), the above integral for $u\otimes d$.
Then there exists a unique linear $\rho:D\to U\otimes_{\mathbb C}D$ giving that
integral for every $d$ with $v=\rho(d)$. The generator calculation by Levi
recursion and the realization of the test and distribution spaces are inputs
to this formulation.
