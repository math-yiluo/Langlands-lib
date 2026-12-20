# Block summands from finite cyclic coefficients

`powerBlockInclusion` includes a covered block with determinant in the subgroup of nth powers into the covered Levi. For a vector in a Levi representation, `HasFiniteBlockCoefficients` asks for finite cyclic coefficients separately on each of these subgroups. The finite-dimensional space of matrix coefficients may depend on the block.

Suppose the representation preserves norms and admits a bounded linear map to the product of the block quotient spaces in L², equivariant under the product of the power subgroups. Under Mezo's Assumption 1 in positive rank, `discrete_contractions` puts each partial pairing of the image of a genuine vector satisfying the finiteness condition in the discrete part of the corresponding block action.

The proof uses the translation formula in `KPLeviPartialPairing`. Composing the given map with a partial pairing intertwines the action of one power subgroup. The single-coordinate lifts of the central coefficients show that the resulting vector is genuine. The intertwiner preserves finite cyclic coefficients by `HasFiniteCyclicCoefficients.map`, so `mem_block_discretePart` applies.

If the vector belongs to a closed genuine invariant subspace and has nonzero image, `globalBlockMap_of_finiteCoefficients` obtains genuine irreducible block summands and a nonzero equivariant multilinear map into that subspace. A separated product from irreducible summands pairs nontrivially with the image by `pairing_of_discrete_partialBlockPairing`. The adjoint construction `HasEquivariantBlockMap.of_l2Pairing` gives the map. Centrality and irreducibility then force the prescribed character on each selected summand by `HasEquivariantBlockMap.scalar`.

This is an internal consequence of these Hilbert space and covered block results.
