# Interchange and twisting in a common block catalog

The comparison in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets*, §§1.5–1.6 and
Theorem 5.4.1, interchanges the two special linear arguments while
retaining the Weil twists on the two endoscopic factors. This module
provides inputs to `AubertFamily.alignment` in the coordinates of
`LocalBlockTwist`.

## Commutation with the twisting characters

`CommonTwist` requires that a self-dual twisting character induce the
same homomorphism on the common Weil group for every block. The
comparison of Arthur classes includes equality of dimensions. The
ordinary catalog gives this condition by its fixed pullback to units.
For `ECR.WeilCatalog` it follows from the specified pullback, relative
compactness of the self-dual character and equality of twisted classes.

After identifying dimensions, an intertwiner conjugates the twisted
representative to the claimed block. Invariance of trace under conjugation
and the scalar matrix formula give the trace of the twist. `BlockModels`
transports this computation to the table. The character factor depends
only on the Weil coordinate, so the traces agree in the two possible
orders of twist and interchange. Linear independence at a single key
makes the block trace function injective. `BlockModels.interchange` thus
constructs a `BlockInterchange` from `ExchangesAt` at every key.

`BlockModels.exists_interchange` uses `StarCatalogStatement` with
`PacketCoordinates` and compatible ground coordinates for independence,
then `SwapLabelsStatement` to reindex the good occurrences. For a swap
satisfying `SwapComponent`, generator compatibility gives `Swap.Blocks`
and the total and individual block comparisons give `Carries`. The two
statements, exchange permutation, presentations and component compatibility
are inputs to this assembly.

## Complete reducibility

`semisimpleParameters_of_weil` transports an Arthur representative to a
local Weil subgroup via `transportARep`. Its full matrix representation
has unchanged image because the Weil coordinate change is bijective.
Equality of the images identifies the lattices of subrepresentations,
so `Parameter.completeReducibility` applies. For a fixed extension tag
the Weil groups of all indices are isomorphic as topological groups,
by cases on the indices. Consequently `semisimpleParameters_of_key`
needs a single Weil group identification at one key.
