# The adelic Kazhdan–Patterson torus commutator

`kpIdelicDiagonal` takes a tuple of idèles to the corresponding diagonal
matrix over the adele ring. The placewise coordinates use the same
completion identifications as the idelic Hilbert pairing.

`kpIdelicDiagonal_commute_iff` compares the commutator of lifts of two
such matrices with `torusCommutatorPairing` for the product of the
corresponding local Hilbert symbols. It applies to the arithmetic
Hilbert symbol and to its inverse, the convention of Kazhdan and Patterson.

For commuting diagonal matrices the commutator is given by the ratio of
the two orders of the cocycle. The level normalization contributes a
coboundary whose contributions in that ratio cancel. The cochain
comparing the determinant pullback to the Bruhat cocycle also cancels,
so `steinbergKPCocycle_diagonal` gives the local ratio. The restricted
product cocycle multiplies the local values. Almost all factors are one,
so the products over places can be interchanged with the finite
products over diagonal indices.

The local diagonal law and the assembly of the adelic cocycle come from
Kazhdan and Patterson, *Metaplectic forms*, §0.1–0.2.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
