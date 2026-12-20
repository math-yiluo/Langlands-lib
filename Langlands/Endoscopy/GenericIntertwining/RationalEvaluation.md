# Evaluating a rational family on a complex line

The continuation argument in AGIKMS v3, §§1.8 and 2.1–2.3, involves a
varying Jacquet functional applied to a varying intertwiner. This module
gives a compact-model criterion for this evaluation. It uses the rational
families of `NormalizedIntertwining.Basic` and the finite expansion of
`RationalFamily.isEntireFamily_chartNumerator`. The transport argument is
adapted from `NormalizedIntertwining.CocycleWhittakerContinuation` to
analytic functionals defined along a line on a prescribed set.

Write $s(z)_i=d_i z$. Let $P$ be a rational family from the induced
representations with parameters $\theta(s(z))$ to those with parameters
$\theta'(s(z))$. Take an input $f_z$ whose restriction to the maximal
compact is constant. Suppose the linear forms $L_z$ on the target are
analytic on $S$ when evaluated on sections extended from the fixed compact
model. Then `regularEvaluation_of_flat` proves `RegularEvaluation` for
$$
  z \longmapsto L_z\big(P(s(z)) f_z\big).
$$
This scalar is meromorphic on $S$ and analytic at every point of $S$
where the chosen presentation has nonzero denominator.

The proof first takes a linear left inverse of compact restriction for
the target at parameter zero. Apply this inverse to the compact-chart
numerator on the fixed restriction of $f_0$. The result is a finite sum
of fixed vectors with entire coefficients. On the line it is exactly the
transport of the actual numerator to parameter zero, by the chart identity
and constancy of compact restriction under `extendParameterEquiv`.
`analyticOnNhd_of_entireFamily` pairs this sum with the transported
functional and gives analyticity on $S$. Finally the denominator is entire
on the line, so multiplying by its inverse gives the two conclusions.
The argument does not require analytic dependence of a functional on the
whole parameter space or a topology on the inducing vector space.
