# The inner covering Levi and the symmetric roots

The inverse image of a Levi in a simply connected cover can still have a
central torus. Its roots need only form a subsystem of the ambient roots.
This construction relates [inner coordinates](DiagramInnerCoordinates.md)
to [the root comparison for a covering Levi](DiagramLeviRoots.md).

Let $e$ be the covering lattice map in inner coordinates. Assume that
$e$ carries the Levi coroots to their ambient coroots and that every
ambient root vanishing on the fixed cocharacters belongs to the Levi.
The second hypothesis holds in particular if the Levi is cut out by
a family of fixed cocharacters. The first is the coroot compatibility of
the covering map and is a separate input.

`matches_index` identifies the barred coroots by the inner equivalence.
For the roots it evaluates the compatibility of the pairing on the
selected Levi root, whose pullback is the barred root.
`leviRoots` takes the ambient embedding in the inner datum. Surjectivity
of the inner equivalence reduces restriction of a root along $e$ to
`ambientRoot`. A Galois element sending a root to its negative forces
its integer pairing with every fixed cocharacter to vanish. Thus the
centralizer hypothesis supplies all the symmetric roots.

This is the support required by the [Lie factor](CoveringLevi/DiagramLieFactor.md).
Regularity on the cover follows by restriction from ambient regularity.
In the other direction, nonvanishing of the product and its evaluation
at integral units use only symmetric roots. The same restriction applies
to the [common matching calculation](CoveringLevi/PinnedCommonMatch.md). The Lie
orbit, its ramification and cancellation formulae, and the integral
comparisons use this root embedding throughout. A comparison with the
full derived cover still applies through `DiagramRootCover.toLevi`.
