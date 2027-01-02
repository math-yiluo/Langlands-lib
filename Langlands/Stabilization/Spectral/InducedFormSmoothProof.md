# Differentiating an inducing form in the Hilbert model

`inducedFormSmooth` proves [InducedFormSmoothStatement](InducedFormSmooth.md)
for any right action $\rho$ satisfying `IsRightAction` at parameter zero.
Let the square-integrable inducing form $\phi$ represent $x$ and write
$\sigma$ for the archimedean restriction of $\rho$. Then $x$ is smooth for
$\sigma$. For every complex enveloping element $Z$ and adelic $y$,
$$
\rho(y)d\sigma(Z)x \quad\text{is represented by}\quad
g\longmapsto (Z\phi)(gy).
$$
Here $Z$ acts on the infinite slices before right translation. The equality
of representatives holds almost everywhere for the weighted Iwasawa
restriction measure, separately for each $Z$ and $y$.

## Reproduction

By `exists_smoothInfiniteReproducer`, smoothness of the infinite slices,
compact finiteness and center finiteness give a smooth compactly supported
kernel $\kappa$ reproducing
$\phi$ on all its infinite slices at once. Write $i$ for the inclusion of
the archimedean group. In compact and Levi coordinates the scalar
integrand is
$$
(a,k,\bar m)\longmapsto \kappa(a)\phi(m k i(a)).
$$
Here $m$ is embedded by the Levi inclusion. This function is continuous
on the product with the rational Levi quotient because the continuous
function upstairs is invariant under left multiplication by rational
Levi points. For each $a$ it represents the image in the ambient $L^2$
space of $\kappa(a)\sigma(a)x$. The family is Bochner integrable by
continuity and compact support. Pass the inclusion through the integral
and use `coeFn_integral_l2_ae_eq` to compute its representative. The
scalar reproducing identity gives exactly the restriction of $\phi$.
Thus $x$ is a Gårding integral. The isometries $\sigma(a)$ have continuous
orbits and hence act jointly continuously, so `isSmoothVector_gardingIntegral`
gives smoothness.

## Differentiation

The proof adapts the [canonical quotient argument](../../Global/CanonicalL2LieDerivativeProof.md).
For a smooth vector $v$, compose its orbit with a bounded linear map $J$
into $L^2$. Suppose that for each $a$ the resulting vector has
representative $q\mapsto f_q(b_q a)$ with each $f_q$ smooth. Along an
integral curve of a left-invariant field $Y$ through the identity, the
Hilbert derivative is $Jd\sigma(Y)v$ and the scalar derivative is
$(Y f_q)(b_q)$. The Hilbert difference quotients converge in measure, so
one sequence converges almost everywhere. Intersect the countably many
full-measure sets where the corresponding difference quotients agree.
Uniqueness of the limit identifies the representative of the derivative.

Apply this argument for each fixed $y$ with $J$ given by $\rho(y)$
followed by inclusion into the weighted $L^2$ space. At $q=(k,\bar m)$
use the infinite component of $mky$ for $b_q$ and its finite component
as the slice index. Since $\rho(y)\sigma(a)=\rho(y i(a))$, the
representative hypothesis for $y i(a)$ evaluates the slice at $b_q a$
with its finite index unchanged. This gives the derivative formula at
$y$. Retaining the formula for all $y$ allows iteration without assuming
that every translate is compact finite. `complexEnveloping_induction`
now uses the identity, addition, complex scalar multiplication and left
multiplication by real Lie generators.
