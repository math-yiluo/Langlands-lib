# Restriction of the contour to induced twists

`FibreFourierStatement` is the Fourier inversion step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, X.4.2, pp. 1183–1185,
in product coordinates. This gives the non-invariant Fourier formula used
in `InvariantDescentStatement`.

At the height $X$ choose coordinates $(u,t)$ on the full contour with
product measure $\mu\times\nu$. Here $u\in\Omega$ varies along the twists
from $M$, and $t\in T$ is transverse with identity $a$. The fibre over $X$
is parametrized by the dual variable $z\in Y$. Let $e(u)$ denote evaluation
of the shifted inducing parameter at $X$. Use `contourCoefficient` and set

$$
G_l(t)=\int_\Omega e^{-e(u)} F_l(u,t)\,d\mu(u),\qquad
H_l(z)=\int_{\Omega\times T}\chi_z(t)e^{-e(u)} F_l(u,t)\,d(\mu\times\nu).
$$

These are `FibreFourier.partialCoeff` and `FibreFourier.full`. A transverse
phase at the chosen origin of the affine height fibre can be included in
$F_l$ with value one for that phase at $a$. In the application $F_l$ uses
the character of $\sigma$ on the constant term and $c_l=d_R^g(m,l)$.
The non-invariant induction formula is the input
$J(u)=\sum_l c_l F_l(u,a)$. The assertion gives integrability of the
weighted contour integrand for $J$ and

$$
\int_\Omega e^{-e(u)}J(u)\,d\mu(u)=\sum_l c_l\int_Y H_l(z)\,d\rho(z).
$$

The two choices of measures and signs are as follows.

* For a finite-dimensional real inner product space $B$, take $T=Y=B$
  with Euclidean volume, $a=0$ and
  $\chi_z(t)=\exp(-2\pi i\langle t,z\rangle)$, the normalization of
  `WeightedReal.heightCoefficient`. Require $G_l$ continuous at zero.
* In lattice coordinates take $Y=\mathbb Z^I$ with counting measure,
  $T=(S^1)^I$ with invariant probability, $a=1$ and
  $\chi_z(t)=\prod_i t_i^{z_i}$. Here $t_i$ records the **negative**
  imaginary exponential, so `TorusFourier.torusCharacter` supplies the
  inverse phase. Require $G_l$ continuous on the torus.

In both cases require integrability of the weighted joint integrand,
its restriction at $a$, and $H_l$, only when $c_l\ne 0$. The restriction
needs its own hypothesis since the slice may be null. The result assumes
compatible coordinates and measures and does not construct them or verify
regularity of the character families. `FibreSupportStatement` supplies a
support criterion for the last integrability condition.
