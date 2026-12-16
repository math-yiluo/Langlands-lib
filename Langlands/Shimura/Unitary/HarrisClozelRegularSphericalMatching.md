# Pullback of regular spherical matching to the division group

`isMatchingAt_of_unitaryRegularStableMatching` adapts the chart argument of
`HarrisClozelSphericalMatching` to `UnitaryRegularStableMatching`. The key
restriction is already in `IsMatchingAt`. Each rational unitary element `a`
it tests is regular, and each comparison comes with a point `y₀` of the
exact twisted norm fibre.

## Transport to the chart

Let `e` be `divisionRationalChartContinuousEquiv D c`. The image of the
division Haar measure under `e` is Haar and right invariant. The linear
level is open and its preimage is the division chart level, so it has
volume one for the image measure. The unitary measure is unchanged and its level also has
volume one. The chart intertwines `divisionRationalLocalTwist` and
`chartTwist c` and takes the unitary inclusion to `chartUnit c`. Both twists
are continuous. The chart image of the local point of `a` is the image under
`chartUnit c` of `chartDiagonalUnitaryPoint D p ha`, since the underlying
unit on each side is the extension of `a`.

## Comparison on the fibre

`isUnitaryRegular_chartDiagonalUnitaryPoint` supplies regularity at this
diagonal point. `isChartOrbitalMatch_of_regular` now extracts equality of
the stable sums with all signs one. The off-norm vanishing clause in the
hypothesis is unused. The point `y₀` maps to a twisted preimage of the
specified chart point.

`isStableFibreMatching_of_chart` applies this equality to the representatives
of the exact norm fibre and of the ordinary stable set. The twisted list
still represents all classes with conjugate norm, since twisting a point by
a conjugator can put its norm in the exact fibre. The same indices and
points serve on the ordinary side by regular stable conjugacy. A common
tangent volume realizes the transported centralizer Haar measures. Uniqueness
of the associated measures and of the compatible quotient measures then
identifies the orbital integrals with those for the original choices.

`MatchesOnFibre.pullback` returns the comparison to the division group with
linear test composed with `e`. The place version follows by
`isPlaceStableFibreMatching_iff`, with the given representatives and ordinary
conjugators.

## Spherical specialization

`isMatchingAt_spherical_of_regular` applies the regular spherical fundamental
lemma at the supplied unramified prime to the given base change `B` and
arbitrary linear Hecke element `φ`. The first theorem applies with unitary
test `B.hom φ`. `regularSphericalMatching` pairs the two theorems to prove
`RegularSphericalMatchingStatement`.
