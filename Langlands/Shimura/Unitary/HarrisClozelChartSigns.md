# Centralizer signs in the regular chart comparison

`isChartOrbitalMatch_of_signed` deduces the unsigned stable sum identity
at a point from `UnitaryStableMatching` for the two spherical functions.
It assumes semisimplicity of the unitary point, regular semisimplicity in
the chart, commutativity of the reference algebra commutant on all affine
tests and existence of a commutative reference model. The two ambient
Haar measures are right invariant and assign volume one to their levels.

For each ordinary representative, the regular stable conjugacy criterion
provides a chart conjugation from the reference point. For each twisted
representative the corresponding criterion gives a conjugation to its
twisted norm. `ordinaryChartModel` and `twistedChartModel` use the test
subgroup comparisons of `HarrisClozelCentralizerConjugation` to transport
the point coordinates of the reference model.

The connected reductive reference group is commutative and therefore
quasi-split by `isQuasiSplit_of_commutative`. Use it for the quasi-split
centralizer. Both transported models have this same underlying group, so
reflexivity supplies the étale inner form witnesses. Every exponent in
`centralizerSign` is the difference of the same split rank with itself.
Apply the signed identity with these choices and the given associated
measures. Simplifying all signs to one gives `IsChartOrbitalMatch`.
