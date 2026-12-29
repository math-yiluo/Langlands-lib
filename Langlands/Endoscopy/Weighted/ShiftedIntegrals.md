# Recovering the unit value from two integral formulas

The limit in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.2, pp. 185–187, involves a sum over an
interval of Levis. The root coefficients and the use of two centers in
induction are motivated by II.1.5, pp. 194–196 and II.1.7, pp. 199–203.
The construction here separates the linear data used to form that limit
from the geometric hypotheses needed to identify it.

## The linear construction

`ShiftedIntegrals` assigns coefficients to rational orbits and gives
shifted integrals for each Levi, torus point and ambient measure. Each
integral is linear in the ambient test and in the input distribution.
`sums` evaluates the integrals at the chosen basic orbital distributions,
multiplies by the coefficients and adds over the interval. This gives a
linear map on tests. `Builds` specifies the full map on tests and
distributions obtained by interpolating these sums and applying the
linear extension of the limit in `UnitLimit`. `builds_limit` verifies this
specification for `PointMeasures.limitOrdinary` with the given group,
measure, twisted space and base point.

On a multiple of a basic orbital distribution, `sum_on_orbit` computes
the interpolation by applying the integrals directly to that multiple.
`AtPoint.of_value` uses proportionality of point measures on the same
orbit to allow a different normalization for the input. This step uses
unitarity of the character.

## Identifying the limit

`RootList.CommonOrbit` asks for a single height orbit with its charts.
The shifted values in the descent and the values used to build the
ordinary form must both be realized as ordinary unit integrals on this
orbit near the identity in general position. They may use different
projected orthogonal families. `CommonOrbit.compare` identifies both
values with the same deformation value by `HeightOrbit.generic_eq`.
Finiteness of the interval gives simultaneous agreement.

`AtPoint` also requires that the coefficients on the specified orbital
line are the signed Gram coefficients `onFlat` for the supplied root
list. Under the join formula for the Levi spaces and separation of
constants, `AtPoint.normalized` identifies the interpolated sum near
the identity with `intervalSum`. Its convergence follows from the height
orbit normalization. Thus the unit evaluation of a form built as above
is the limit required by `RootList.Normalized`. No assertion of
convergence is made away from these hypotheses.
