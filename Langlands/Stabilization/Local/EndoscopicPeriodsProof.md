# Elliptic spectral identity by comparison of height slices

`Langlands.Stabilization.Local.EndoscopicSpectrum.endoscopicPeriods` proves
[`EndoscopicPeriodsStatement`](EndoscopicPeriods.md): `restriction` proves
`RestrictionStatement`, and `elliptic` derives `EllipticStatement` from
`Schwartz.FourierSeriesStatement`. The argument follows the elliptic case
of C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.3.6, printed pp. 965–966 (source identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`), in one chart containing
both lattices. The proof below is the one implemented in Lean.

## The imaginary contour

`contour_zero` and `contour_zero_mk` identify the imaginary contour at the
class of $\mu$ with the point of the parameter $i\mu$, using
`LatticeDescent.point_shift` for the difference between $\mu$ and the chosen
representative of its class, which is a period. `contour_zero_injective`
shows that this contour is injective: if two classes give the same point,
the fibre criterion of `Spectral.affineRational` makes the difference of
their representatives a period.

`project_imag` shows that the normalized translations of `LatticeDescent`
do not change a lift whose values on imaginary parameters come from a
function on the real torus of $\Lambda$: translating $\mu$ by a period of
$\Lambda$ does not change its class, and each step
$F\mapsto(F(\cdot+i\mu)-cF)/(1-c)$ fixes such values.
`interpolate` turns a function $b$ on the real torus with
$b(t)K(t)=g(t)$ on the imaginary contour, wherever the denominator $K$ is
nonzero, into a function $F$ on the complex torus with imaginary
restriction $b$ and $FK=g$ off the zeros of $K$: take $g/K$ off those zeros
and, on them, the extension of $b$ along the injective contour.

## Restriction of coefficients

`series_ambient` rewrites each Fourier series as a sum over the whole space
of the coefficient function extended by zero. For a coefficient function
supported on the intersection of the two lattices, the series for $\Lambda$
and for $\Gamma$ therefore agree at every class lifted from the real dual.
Rapid decay passes from $\Gamma$ to $\Lambda$, since the restriction to
$\Lambda$ vanishes outside $\Gamma$: on $\Gamma$ use the given bound, and
take its maximum with zero.

For rationality, apply `LatticeDescent.latticeDescent` to the rational
extension $f$ on the torus of $\Gamma$. It gives a denominator $K$ on the
allowed coroot rays for $\Lambda$, a list of steps and a regular numerator
$g$ on the torus of $\Lambda$. The series for $\Lambda$ at the class of
$\mu$ equals the lift of $f$ at $i\mu$, so by `project_imag` the projected
lift of $f$ has the same values on imaginary parameters, and the identity of
`latticeDescent` becomes $b(t)K(t)=g(t)$ on the contour wherever
$K(t)\ne0$. `interpolate` then produces the rational extension required for
$\Lambda$.

## The elliptic case

Let $x$ be given. For a height $y\notin\Lambda$, every orbital index has
height in $\Lambda$, so `Geometric.eval_component` shows that all orbital
values of the ordinary slice at $y$ vanish, and by `orbitalQuotient` the
slice is zero. The transfer equation `TransferChart.Realizes` identifies
the stable components $\Phi(x)(y)$ with transfers of that slice, so they are
zero too. This is the first conclusion.

For each elliptic datum $e$, apply `restriction` to
$y\mapsto\pi_e(\Phi(x)(y))$, which vanishes outside $\Lambda$ by the first
conclusion and outside $\Gamma_e$ by hypothesis. The character
decomposition and the transfer equation write the assembled coefficient at
$y\in\Lambda$ as the sum over $e$ of these restricted coefficients. The good
sequences form the submodule `EndoscopicSpectrum.sequences`, so the sum has
rapid decay and a coroot-rational extension. `rapid_summable`, from the
Fourier series theorem, permits exchanging the finite sum over $e$ with the
Fourier summation, and the comparison of series in `restriction` gives the
identity (1) on p. 966.
