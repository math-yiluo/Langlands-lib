# Restricting real orbital forms to closed supporting sets

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), II.1.10 (5), p. 215 and V.2.1 (6), pp. 496–497, use restriction
to derived cosets in the argument for central projection. For ordinary
orbital integrals one can justify dependence on values along the cosets
by proving an order zero bound. `RealOrbitalOrderStatement` gives this
analytic step for the span defined by `realOrbitForm`.

Given absolute convergence of the neutral orbital integrals on all compact
smooth tests, every raw form \(F\) in the orbital span satisfies
`OrderZeroOnCompacts`. For each compact \(K\) there is \(C\ge 0\) such that
\(\lvert F(f)\rvert\le CB\) if the support of \(f\) lies in \(K\) and
\(\lvert f\rvert\le B\) there. This estimate follows by majorizing the
integrand with a multiple of the absolute integrand for a smooth cutoff
one on \(K\), then passing to finite linear combinations. The estimate also
gives continuity for `testTopology`.

With the regular orbital theorem for `realArchOrbital`, this removes the
continuity condition in `RealOrbitalActionsStatement` from the criterion
for the entire raw span to descend. The remaining condition is that every
generator annihilates the common kernel of the regular evaluations.

Finally, for a form in `realOrbital` and a closed set \(S\), vanishing on
tests supported off \(S\) is equivalent to `DeterminedOn`, equality of the
form on tests agreeing pointwise along \(S\). Indeed a test vanishing on
\(S\) becomes uniformly small after multiplication by a cutoff near \(S\),
without changing its value under the form. The order zero estimate then
gives vanishing. This argument is specific to forms with the order bound.
No restriction property of arbitrary geometric forms is asserted.
