# Normalizer action on even restricted roots

`compactSplitAction` bundles the forward adjoint action of the compact Weyl normalizer on the split part as a linear equivalence. `compactRootAction` is its contragredient on real linear forms. Transport of the bracket equation shows that the adjoint action sends each root space into the corresponding translated root space. Invertibility then gives preservation of roots and of reduced roots.

`VoganRealRootTriple.translate` transports the root vector and coroot by the same element. The bracket normalization is preserved because the adjoint action of a compact element commutes with the Cartan involution. Exponential equivariance gives the conjugation rule for the sign. Consequently every member of the character stabilizer carries even roots to even roots, as in the sign argument of Vogan (1981), Lemma 4.3.22, printed p. 180.

The reflection formulas on split elements and linear forms follow from `ad_reflection`. A reflection negates its own root and commutes with its own square. Transporting the triple by that reflection therefore proves that the negative of an even root is even.
