# Restriction of a frame action to the orthogonal plane

`IsFrameRestriction e G g` expresses that the transformation $G$ in coordinates $e$ acts as the identity on the first line and as the linear equivalence $g$ on the last two coordinates. It requires $g$ to commute with right multiplication by the coefficient algebra.

`IsFrameSplitting.restrict` constructs this restriction for a unitary transformation fixing the first vector, assuming the line coefficient of the original form and the norm of the first vector are units. Pairing with the first vector recovers the first coordinate. By `frameUnitary_right` the transformation fixes its full right span. Thus projecting onto the plane gives a bijective map commuting with right multiplication. By `IsFrameRestriction.isometry` this map preserves the restricted pairing.

`measurePreserving_first_of_split` transfers additive Haar invariance across continuous additive product coordinates when the action on the second factor is trivial. The first and second factors are locally compact second countable Hausdorff groups with their Borel structures. By `exists_addHaar_prod_right` the transported measure factors with any specified additive Haar measure on the first factor. Testing on rectangles with a compact set of nonempty interior in the second factor allows cancellation of its positive finite mass.

`IsFrameRestriction.paired_measurePreserving` applies this argument to two restrictions. The linear coordinates are continuous in the module topologies. `pairedPlaneCoordinates` collects the two planes in the first factor and the two fixed lines in the second. Thus if the product of the original transformations preserves additive Haar measure, the product of the restrictions does too.
