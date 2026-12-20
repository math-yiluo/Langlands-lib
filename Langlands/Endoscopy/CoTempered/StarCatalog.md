# Traces in the common Arthur block catalog

`StarCatalogStatement` is an auxiliary result for the use of individual
Arthur summands in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§§6.5 and 7. It makes explicit the character calculation behind comparison
of block labels and recovery of their multiplicities from a trace identity.

`PacketCoordinates` gives a key at which the blocks are irreducible and
the map to Arthur conjugacy classes, with dimension included, is injective.
`BlockModels` supplies a common group and represents each label there by a
single Arthur representation. For each key it identifies the Weil groups
and provides change of basis matrices for the blocks. `GroundCompatible`
requires that Weil elements at two keys correspond exactly when their
images in the ground Weil group agree.

The first conclusion, `BlockTraceCatalog`, characterizes equality of two
labels by equality of traces at all such pairs of Weil elements and all
common arguments in both copies of $\mathrm{SL}_2(\mathbb C)$. The second
is complex linear independence of the full Arthur trace functions at each
key. Relations involve finite sets of labels even if the catalog is infinite.
