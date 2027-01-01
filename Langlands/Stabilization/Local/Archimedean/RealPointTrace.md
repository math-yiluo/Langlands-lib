# The local pointwise spectral expansion of real epsilon

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.8.7, printed pp. 1130–1134, especially (7)–(9). This gives the construction
at a regular point of an exponential torus chart and the symmetry and trace
formula in (iii)–(iv), conditional on the inputs below. The uniqueness is
among continuous coefficients of polynomial growth on each spectral plane.

## Geometric inputs

Write $X$ for a point in `T.domain`, $L=\sum X_i^2$ for the Laplacian
symbol in orthonormal coordinates, and $\mu$ for the chart's additive Haar
measure. `LocalParametrix` at exponent $t$ is the localized elliptic identity
$\delta_X=\chi+\partial_{L^t}\psi$ of (6) after cutoff and translation,
expressed by testing against every function smooth on the regular domain.
The theorem uses it with $t=mr$. Both functions have compact support there.
For auxiliary tests of order $a$ the required orders on $\chi,\psi$ are
$a$ and $a+2m(r-1)$ respectively. The strict inequality on $2m$ on p. 1132
leaves at least this many derivatives for the cutoff fundamental solution.
The existence of such an elliptic parametrix is an input.

The orbital function at $X$ is the evaluation `T.value` on `D.epsilon h f.val`
from the compact correction and theta difference. `D.Realizes` identifies
this function with the endoscopic minus ordinary weighted integral for each
compact-finite class. `T.Equations` gives the differential systems with common
terms from larger Levi spaces. `FiniteCentreImage T.hc` is the finite-module
and transpose stability assumption of `LaplacianPowers`.

## Spectral inputs and conclusion

`WeylTrace.CentralSymbols` expresses the eigenvalues $e_z$ as evaluations of
central polynomials at the affine parameters $\mu(\tilde\sigma)+\lambda$,
using the same polynomial on all planes. It requires invariance of the values
under the affine Weyl maps. The central action must preserve compact-finite
classes and multiply their spectral evaluations by $e_z$.

`Chart.finitePairing` is the integral in (1) for an auxiliary function. On a
smooth test it agrees by definition with `Chart.epsilonPairing`.
`Chart.FiniteExpansion` assumes the extended integrated formula for tests of
class $C^a_c$, the part of (3) and (1) needed at (8), including continuity,
polynomial growth and symmetry. No linearity or estimates of higher derivatives
are imposed on the extension here. `WeylTrace.Multipliers` supplies the rapid
invariant multipliers used for separation. The symmetry convention throughout
is `AffineSpectrum.Symmetric`, with `S.z` the character multiplier. In the
bilinear trace convention it is the inverse of the transported representative
scalar, as explained in `AffineSpectrum`.

`RealPointTraceStatement` gives $r>0$ and for each $m$ a choice of $z_i$ with
even symbols satisfying (5), with $i=r-j$. For every admissible extension
$v$, point and pair of tests as above, `pointCoefficient` is
$$
\xi=v(\chi)+\sum_{i=0}^{r-1}e_{z_i}\,v(\Delta^{mi}\psi).
$$
Here $\Delta$ is `torusLaplacian`. This is the unique `PointSolution` for the
orbital evaluation of epsilon. Thus its pairings with each compact-finite
character family are integrable plane by plane, their integrals sum to that
evaluation, and the coefficients are symmetric, continuous and polynomially
bounded on each plane. The assertion does not include smooth dependence on
$X$ or the uniform estimates near the singular set.
