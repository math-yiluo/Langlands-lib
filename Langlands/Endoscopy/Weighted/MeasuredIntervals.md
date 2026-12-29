# The ordinary form of a family of measured orbits

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–187 and II.1.5, pp. 194–196 describe the sum
of shifted integrals and extension to geometric distributions. This
construction implements that prescription at the unit test, with
explicit height orbits, quotient measures and root data.

## Haar coordinates and the signed sum

`MeasuredIntervals` fixes an interval of Levis, its upper root system,
an ambient twisted space and a twisted compact open of Haar mass one.
Each basis distribution of `OrbitalBasis` is assigned a subgroup, a
quotient measure, a height orbit and a list of root directions, characters
and scales. The assignment of the orbit data to the basis distributions
is input. The subgroup and list may vary with the rational orbit.

`TwistedUnit.map_ad` applies the left chart to the adjoint automorphism
at the origin of the twisted compact open. Equality of the left and right
cosets gives preservation of the compact subgroup. Thus `volume` and
`ordinary` use the same coset, group and measure as the projected tests.

`integrals` uses the signed Gram coefficients of `onFlat` and extends
the linear forms `HeightOrbit.intervalTest` in the distribution variable
from their values on the chosen basis. The measure argument is taken in
the coordinate given by the mass of the chosen compact open. The
construction uses this coordinate for all measures, with the integral
identification stated at the fixed normalized Haar measure.
`integral_basic` computes the resulting linear map at a basis vector.
`unitSums_eq` identifies the signed sum there with the interval sum of
the projected tests. `ordinary` uses the linear extension of the limit
from `UnitLimit`.

## Where the construction gives genuine limits

`Charts` requires both charts for each of the supplied height orbits.
`onOrbit` uses their integrability consequence to identify the projected
tests in general position with ordinary twisted integrals.
In characteristic zero, under separation of constants and with a
nontrivial filter of general positions, `normalized` allows another
formula for the same ordinary integrals to compute the unshifted value
at a basis vector. The proof compares the two formulas on their common
height orbit before taking the limit.

For a unitary character, `tendsto` passes from convergence on the basis
to convergence on every geometric distribution by linearity.
`independent` compares with another linear family agreeing near the
identity in general position on each basis vector. If its limits there
are given by a linear form, that form agrees with the constructed unit
form throughout the geometric subspace. This uniqueness assertion
does not extend to arbitrary distributions or to tests for which
integrability has not been established.
