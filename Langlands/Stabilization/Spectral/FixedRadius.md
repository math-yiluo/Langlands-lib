# Summation at fixed radius

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, printed p. 1206, decompose the discrete distribution at
height zero over all pairs $(\nu,c^V)$. Their $t$ in $\rho_{t\text{-disc}}$
on p. 1203 designates discreteness in the trace formula. In X.5.2 on
p. 1207 they discuss omitting a separate sum over the imaginary part of
the infinitesimal character. Here we additionally group the terms by a
radius function. For the imaginary-part norm and the test extended by the
outside unit, the group of terms at radius $t$ is
$$
 I^{\tilde G}_{\mathrm{disc},t}
 =\sum_{\|\operatorname{Im}\nu\|=t}\ \sum_{c^V} I_\nu(c^V,0,f_V).
$$
`FixedRadiusStatement` gives the summation step for the normalized
expression in `NormalizedDiscrete`. Absolute convergence here is derived
from an explicit analytic premise. It is stronger than the formal
decomposition alone.

## The index set

Let $K$ be a compact open level of `awayPoints F G V` whose inclusion
in the adelic group gives `CanonicalSelectedTrace.outside L V`. The
set `pairs` consists of pairs $(\nu,\chi)$ with $\chi$ a complex algebra
character of the full `LevelHeckeAlgebra` at $K$. The input can restrict
to the admissible pairs. `heckeLabel` keeps $\nu$ and assigns
$$
 c(g)=\chi(1_{KgK})
$$
on the away subgroup, extending by zero elsewhere. This is the mass-one
level convention of `SelectionAgreement`. The statement includes
injectivity of `heckeLabel`, so a pair occurs just once.

## The analytic implication

Use `Measure.haar` on the adelic group, any integrable $f$ there, the
normalized datum $B$ and the proper family $P$. For the displayed source
formula $f$ is the restricted adelic extension of $f_V$. The virtual trace
is `Operators.trace` of `piDisc`. It uses the inverse central determinant
once in the normalized test and each regular-class weight once. Write
$T_s(p)$ for this trace at label $s$ and frequency $p$. The coefficient
at height zero is $\int T_s(p)\,dp$, with the Euclidean volume used by
`NormalizedDiscrete.coefficient`.

Assume `NormalizedDiscrete.LabelTraceBound` for the image of `pairs`.
This supplies componentwise integrability and summability over all labels
of $\int |T_s(p)|\,dp$. Then for every real-valued radius function and
every $t$, the norms of the coefficients on the fiber are summable and
the coefficients have sum `NormalizedDiscrete.atRadius` for that image.
This is an unordered sum over pairs. Taking the radius to be
$\|\operatorname{Im}\nu\|$ gives the specified grouping. The choice of
infinitesimal-character coordinates, the admissible pairs and the proof
of the joint label bound remain inputs to that application.
