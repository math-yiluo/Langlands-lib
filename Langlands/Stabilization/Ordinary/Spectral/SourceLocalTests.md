# Finite transfer tests and central source tests

The product argument of Arthur, *A stable trace formula III. Proof of
the main theorems*, §5, pp. 71–73, allows arbitrary local tests at the
original places. This module relates two descriptions of these tests on
one finite component.

A `SourceFactor.Identification` gives a topological group isomorphism
from the points of the transfer component to the source points, and a
surjection of the central group onto the chosen central subgroup. The
embeddings and characters must agree under these maps. `pull` composes
a compact source test with the isomorphism. The almost compact condition
provides bi-invariance under a compact open subgroup, hence local
constancy. If the source support lies in $ZC$ for compact $C$, lift the
inverse of the central factor to bring each nonzero point into the
inverse image of $C$.

Conversely, pull a component test back along the inverse isomorphism.
Its nonzero set is closed by local constancy, so the component support
condition yields compact support modulo the central subgroup for the
whole topological support. Surjectivity on that subgroup gives the
central character law. `level_of_central_support` supplies bi-invariance
under a compact open subgroup. `exists_mem_centralCompact` then uses
compactness of the central height fibres to construct a source test.
Pointwise comparison proves bijectivity, giving `equiv`.

`restricted` uses the spectrally supported subspace of the source.
`mem_range_restricted` tests membership by the inverse isomorphism, and
`restricted_surjective` applies when every label is allowed. `single`
extends the resulting component test by zero. The corresponding range
criterion and surjectivity for the entire transfer test space assume a
single component. No identification of different components is asserted.
