# Transport of group orbit measures through Jordan coordinates

The descent of the weighted orbital integral in Waldspurger,
*À propos du lemme fondamental pondéré tordu* (2009), §4.4,
pp. 144–146, uses compatible measures on the stabilizers before and
after descent. `OrbitPair` records the measures for two group
representatives along with the equality of the transported Haar
measure with the image of the Lie stabilizer measure. The starting
measure is the one in the Lie class chart.

`JordanPoint.exists_pair` constructs such a pair for an arrangement
and a Jordan point under `HasExponentialDecomposition`.

1. The connected group stabilizer at the moved representative is the
   image of the Lie stabilizer by `JordanPoint.moved`. The inclusion
   is closed, so its restriction gives a topological group isomorphism
   onto the image. Compose with the ambient change of coordinates and
   push the Lie stabilizer Haar measure forward.
2. Pull back this subgroup measure along the conjugation isomorphism
   `SurvivingClasses.shift` to the original stabilizer. The measure
   pushes forward again exactly, by cancellation of the two maps.
3. For both subgroups use `compatibleMeasureExists` with the ambient
   Haar measure of the regular presentation. Right invariance of this
   measure follows by transporting it to the rational reductive group,
   applying `RationalLie.haar_right`, and transporting back. Both
   stabilizers are closed and their Haar measures are right invariant
   by transport. Second countability and local compactness supply
   regularity of the measures.

This construction gives the quotient measures for the group integrals.
Identifying a specified distribution with the integral in these
measures requires a separate comparison.
