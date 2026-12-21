# The central torus in the height domain

In Arthur, *A stable trace formula I. General expansions*, §1, pp. 12–14,
the central character condition uses translation by the points of \(Z\)
on \(G_V^Z\). Section 4, pp. 53 and 56, uses this convention on components.
`CentralHeightStatement` spells out the compatibility of these definitions.

`torusHeight` sums the normalized character logarithms of the local points
of the torus, each inserted separately into its adelic group. Passing a
local central point to the completion commutes with the component
embedding. The height of the embedded tuple is the image of `torusHeight`
under the linear map dual to restriction of rational characters.

Consequently the embedded adelic torus lies in the adelic height domain
and the finite product lies in the corresponding componentwise domain
for every tuple of local indices. The latter inclusion is the `center_mem`
condition for geometric tests. It makes no assertion about the choice of
test space or the unitary character.
