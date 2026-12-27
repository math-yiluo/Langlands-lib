# Standard stabilizer measures on the faces of the cover

This is an internal measure comparison in the descent to Lie integrals in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4. A cell comparison specifies an ambient Haar measure of mass one on the integral subgroup and a stabilizer measure compatible with the covering quotient. These can be compared to those of a given covering orbit measure with that same quotient.

`Comparison.stabilizerEquiv` equips the restriction `stabilizerIso` from `LocalFaceStandard` with the measure preservation supplied by `map_stabilizer`. The latter compares both compatible product formulas on the open integral subgroup.

`Comparison.standard_iff` uses the existing pullback of the mass-one condition and the pushforward along this isomorphism. The largest compact subgroup and its mass are preserved in both directions. Reinterpreting the covering orbit at the equal vector of each face proves `Measures.standard_iff`. This reduces the standard normalization of every face to the same condition on the covering stabilizers. It does not assert that an arbitrary covering normalization has that property.
