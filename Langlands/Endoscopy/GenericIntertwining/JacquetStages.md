# Jacquet integrals in stages

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.8 defines the Whittaker functional by
continuation from a scalar integral. For the passage to a larger Levi in
§2.3 this module proves the integral comparison on a region of absolute
convergence. It treats a single parabolic at a time so the two sides of an
intertwining relation may use different regions.

Write $c,o,i$ for the full, outer and inner Jacquet cells and $w_c,w_o,w_i$
for their long representatives. `JacquetCoordinates` uses multiplication
coordinates on the actual groups of integration,

$$
(n,y)\longmapsto w_o n w_o^{-1}y.
$$

The first factor normalizes the second. The homeomorphism and group data
are hypotheses. `Calibrated` compares the full measure with the product
on one measurable set of positive finite mass. The result on Haar
normalization in `RadicalProduct` then proves that the chart preserves
measure. `Matches` requires the inner character to agree on the first
factor with the transported full character. Multiplicativity gives the
character identity on the entire chart.

Suppose $w_c=w_o w_i z$ with $z$ in the inducing parabolic $P$. The argument
of the full section becomes

$$
w_c^{-1}w_o n w_o^{-1}y=z^{-1}(w_i^{-1}n)(w_o^{-1}y).
$$

`shiftFunctional` composes the inducing functional with the **normalized**
inducing representation at $z^{-1}$. Thus left covariance accounts for both
the Levi action and the half modulus. This correction is the identity for
$z=1$. Assume that the outer half modulus is one at $w_i$, as happens for
a compact lift by `Refinement.half_of_compact`. It is also one at $n$
because the inner domain is assumed to be a limit of compact subgroups.
`Refinement.jacquet_integrand` therefore identifies the full integrand
with the inner integral's integrand on the slice at $w_o^{-1}y$, times
$\chi(y)^{-1}$.

Given the inner and full Jacquet integral formulas,
`Refinement.isOuterJacquet_of_jacquet` applies scalar Fubini in these
coordinates. It proves integrability and the value of the common outer
integral required by `Refinement.localCoefficient_induce`. No continuation
or automatic convergence of the inner and full integrals is asserted.
