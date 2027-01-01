# The remaining group and the complementary distributions

`OutsideRemainderStatement` combines the analytic steps for the complementary
places of the ordinary discrete comparisons in Arthur §7.4 and Mok §8.4.
The groups and Haar normalizations are those of the two successive finite
splittings. Assume the splitting, span, additional test and product evaluation
statements.

Take a connected reductive adelic group with the ordinary twist and trivial
central subgroup. After removing the places $l$ fix a Haar measure on their
complement. For an additional disjoint family $j$ of finite places, specify
second countable local groups and identify their open identity subgroups
with the respective local point groups.

The result gives `RemainingCoordinates` with a sigma finite,
inversion-invariant Haar measure on `RemainingGroup`, the intersection of
the two projection kernels. The coordinates on the first complement are
the actual local maps and the projection dropping the additional factors.
They cover every tuple in the open subgroups paired with every remaining
point.

For any remaining space satisfying `RemainingTests`, the same coordinates
supply an admissible complementary space on the first complement with
prescribed root and test spans. It admits all the normalized indicator
tensors, and every family of linear local values together with a remaining
linear form gives a unique product evaluation on its tests. Neither the
remaining space nor the local distributions need to be fixed when choosing
the measure and coordinates.
