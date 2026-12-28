# Comparing the unit sum with the stable integral of a Lie section

`localOrbitSection` proves `LocalOrbitSectionStatement`. The isomorphism
$T\simeq J$ gives an isomorphism of the underlying group schemes. Compose
its inverse with `LieSection.fibreIso` to identify $J$ with the stabilizer
fibre at the chosen Lie section. The spectral norm makes the field map to
the separable closure an isometry and hence inducing. Apply
`lieSectionIntegral` with `lieSectionCoordinates`, using the transporters
and finiteness supplied by the local orbit. The first conclusion gives
finiteness of the section classes, so the associated `ReductiveLieOrbit`
is defined.

The isomorphism of tori induces a topological group isomorphism $e$ on
rational points. Thus $e_*dt$ is Haar. The second conclusion of the
integral comparison gives a formula quantified over quotient measures
at the endpoints of the transporters. The auxiliary predicate `UnitFormula`
keeps this quantification together with the representatives. By
`FullLevi.point_id` the representatives for the identity embedding are
exactly these endpoints, so the formula applies with the quotient measures
of the supplied system.

For every class $c$ let $f_c$ be the given isomorphism from $T(F)$ to its
stabilizer. The pushforward of $e_*dt$ by $f_c\circ e^{-1}$ is
$(f_c)_*dt$, the original stabilizer measure. This is `map_transport`, by
composition of measurable maps. The compatibility of the original quotient
measure therefore gives the hypothesis of `UnitFormula`. The sum there is
precisely `LieSumData.unitOrbitalSum` by the definition of `LocalOrbit.data`.
