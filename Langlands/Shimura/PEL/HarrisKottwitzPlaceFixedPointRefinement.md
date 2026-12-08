# Fixed-point sums on refinements of place correspondences

`placeModelFixedPointSum` restricts a coefficient map on a correspondence of place models to the closed fibre and then to the geometric special fibre. It sums the local coefficient traces over geometric points where the first leg equals the second leg followed by the chosen power of Frobenius.

`placeModelFixedPointSum_torsor_refinement` considers a finite geometric torsor over the correspondence scheme. Both legs are composed with the covering projection, and the coefficient map is pulled back along the same projection. If the refined fixed-point set is finite, its sum equals the original sum multiplied by the cardinality of the deck group.

The composition laws for maps on the closed and geometric fibres identify the refined legs on each fibre. Applying `correspondenceCoefficient_refinement` at each restriction shows that the geometric coefficient map is the pullback of the original geometric coefficient map. `fixedPointSum_torsor_refinement` then counts the lifts of each fixed point with their common local trace.
