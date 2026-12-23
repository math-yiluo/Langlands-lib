# Torus coordinates in arbitrary representations of the pinned dual

The embedding in `DualModel.Embeddings` factors through a homomorphism into complex points of the pinned dual group. We call this first map `pointEmbed`. It composes transport on dual tori with the inclusion `dualSection` of the pinned torus. Since transport is an equivalence and the inclusion is injective, the composite is injective.

The weight of a rational character of this pinned torus is an element of the cocharacter lattice of the original datum. The definition `dualWeight` uses the inverse of the character equivalence for the split Chevalley torus. The calculation `dualWeight_eval` applies `gmPoints_charOf` and cancels the identification of the global sections of the complex point with the complex numbers.

To prove `dualSection_diagonal`, apply `exists_hasTorusCharacterDiagonal` to the restriction of the given representation to the pinned torus. Its fixed coordinate change acts by conjugation on rational matrices. The character calculation identifies all diagonal entries with the values of the dual torus point at the corresponding weights. Finally `pointEmbed_diagonal` takes the weights back along the inverse of the coweight equivalence used in transport. This gives the diagonalization required by `IsDualEmbedding` for every choice of torus and every matrix representation.
