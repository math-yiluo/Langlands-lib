# Twisted tensor data under Levi association

The local twisted character value pulls back along a topological group
equivalence. `HasTwistedCharacterValue.comp_equiv` pushes the Haar measure
forward and transports the test function through the inverse equivalence.
The resulting trace identity is `twistedDistribution_comp_equiv`.

For associated block Levis, `associatedBlockIndex` uses the permutation
inverse to match target blocks with source blocks. Within each block,
`associatedBlockReindex` relabels the matrix entries. The block formula for
Levi conjugation identifies these maps with its inverse on the corresponding
coordinate. Relabeling entries commutes with the entrywise field
automorphism, so the transported block σ-intertwiner uses the original
linear map.

`associatedLeviTensorEquiv` reindexes pure tensors and identifies the
transported source tensor action with the target tensor of the transported
block actions. `associatedLeviTensorEquiv_sigma` compares the actual tensor
σ-operators on those pure tensors. These comparisons supply the coefficient
data for comparing the induced character expansions of Henniart–Lemaire,
II.4.5 (3), under Levi association.
