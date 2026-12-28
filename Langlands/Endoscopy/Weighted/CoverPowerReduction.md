# A covering reduction with a power section

In the normalization through the connected centre and simply connected
cover of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.4, pp. 144–146, it is useful to retain the generic isogeny alongside
its integral model. `CoverReduction.PowerData` records the generic
central isogeny, a power section of exponent prime to the residue
characteristic, and the torus property of the special fiber of the
central model. `center_integral` applies power integrality for such a
model. If any positive power of a central torus point is integral,
then the point is integral.

`exists_power_reduction` constructs the reduction and the extra data
together in characteristic zero given a simply connected derived cover,
reductive integral models, an integral extension of the covering map
and `WaldspurgerGroupBound`. It uses the relative central torus in the
derived central isogeny of the target model. This supplies both the
toric special fiber and the generic product isogeny after passage to
the simply connected cover. `IntegralIsogeny.integral` gives the
corresponding isogeny on models. As in `coverReduction_proof`, étaleness
gives the first congruence fibers and base change gives the residue
isogeny.

The dimension estimate `cover_dimension_lt` from the same group bound
allows `IntegralIsogeny.generic_killed` to produce a kernel exponent
prime to the residue characteristic. Descending that power by
`exists_powerSection` gives the required scheme morphism. The result
requires no additional bound and makes no assertion of surjectivity
of the generic product on all rational points.
