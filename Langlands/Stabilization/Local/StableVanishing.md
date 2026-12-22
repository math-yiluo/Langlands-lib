# Stable vanishing on deep contours

`StableVanishingStatement` gives the induction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.2.4,
pp. 959–960. The desired chamber sum for a stable elliptic test on a
proper Levi is

$$
\sum_P \omega_P(X) S^{\tilde M}(\tilde\pi,\nu_P,X,
{}^c S\theta^G_{\tilde M}(f))=0.
$$

Use affine coordinates at a fixed origin. `tr` represents the spectral
function for one fixed test, linearly in the almost compact class. The
model takes representatives as functions on `Torus Λ`. Their values on
poles do not enter the integrals. `chamberCoefficient` uses the shifts
$\nu_P$ and the negative monomial of the lattice displacement. For the
stable compact map, `base` in [StableTheta](StableTheta.md) is ordinary
compact theta followed by projection to the stable quotient of the Levi.

`ChamberData` specifies the roots on one inner product space and a common
height lattice. For each proper elliptic term the smaller root system is a
symmetric subset of the larger one. Its weight is the sum over the fibres
of restriction of chambers, as in VIII.2.1(2), p. 956. The finite lists of
binomial factors in the denominator may depend on the input. For the
chosen lifts of transfers the parent list must contain the child lists
as sublists, so multiplicities count. This models taking a common
denominator before choosing the contours. Every factor has exponent on
a coroot ray.

`Vanishes` combines `HasPolesIn` for those lists with vanishing on every
family of deep shifts. The implication uses two inputs.

* For `base`, the ordinary result of VIII.1.8 evaluated at the stable
  elliptic test supplies `Vanishes` at each group under consideration.
* `Schwartz.VanishingStepStatement` in
  [Schwartz/Vanishing](Schwartz/Vanishing.md) gives the analytic step,
  including passage between the two sets of contours.

Then `Vanishes` holds for the recursive stable subtraction. The theorem
is conditional on these inputs and the spectral and chamber models. It
does not construct the elliptic test, identify its spectral function, or
require descent of the ambient subtraction to stable classes.
