# Orbital measures at all points

For the measure data of `SimilitudeGlobalTests`, choose Haar measure giving the largest compact open subgroup mass one whenever it exists. In the remaining cases use the default Haar measure. A topological group isomorphism from a group with a largest compact open subgroup preserves this choice by `HasLargestCompactOpenSubgroup.map_haar`.

When the ambient group and each twisted centralizer have trivial modular character, all these measures are right invariant. Apply `exists_regularOrbitalMeasures_of_centralizer` to the whole group to supply compatible quotient measures, and evaluate the families on the canonical points of the universal subset. The resulting data specify measures even outside the regular locus.
