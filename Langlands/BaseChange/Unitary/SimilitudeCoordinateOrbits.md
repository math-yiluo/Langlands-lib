# Twisted orbital sums under isomorphisms

`OrbitalCoordinateEquiv` is a measure-preserving topological group isomorphism which intertwines the twists and identifies the two specified subsets. `fibre` identifies the subsets, and `related` proves that twisted conjugacy corresponds by sending each conjugator through the isomorphism. Consequently `reps` sends any finite system of representatives to one with the same indexing.

For each target point, `centralizer` and `quotient` identify its twisted centralizer and left quotient with those at the inverse image. `measures` pushes forward both measures. Haar measure and right invariance are preserved by the subgroup isomorphism, and `isCompatible_map_equiv` transports the Weil integral formula. The orbital integral formula follows by changing variables on the quotient and evaluating the two orbit functions on a representative. Summing this formula gives `sum` for corresponding tests with all signs one.

This is a formal change of variables derived from `RegularOrbitalProfiles` and `QuotientMeasureEquiv` for the regular stable sums of Kottwitz (1986), §4, pp. 249–250 and Clozel (1990), §6.1, pp. 282–285.
