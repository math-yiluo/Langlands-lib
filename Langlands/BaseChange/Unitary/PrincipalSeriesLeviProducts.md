# Intertwining radicals of standard Levi subgroups

For a mirror-compatible permutation preserving the blocks of a standard
Levi, `leviRadicalEquiv` identifies the Levi intertwining radical with the
ambient intertwining radical as topological groups. Both radicals use the
permutation representative and the fixed upper and opposite Borels.

This comparison follows directly from the matrix description in
`PrincipalSeriesRadicalSupport`. A nonzero off-diagonal entry lies above
the diagonal, and the inverse permutation reverses its indices. If the
indices belonged to distinct blocks, the block order would force the same
strict order on their inverse images. Thus every such entry is inside a
block. The ambient radical lies in the Levi, where all membership
conditions are obtained by restriction. In both directions the maps on
underlying matrices are the identity.

`levi_hasRadicalProduct` transports the homeomorphism of a product of two
radicals with a third, including its multiplication formula and the level
condition. `measurePreserving_leviRadicalEquiv` compares Haar measures on a
single radical. The pushforward is regular Haar, and its mass on the
ambient level intersection is one since the preimage is the Levi level
intersection. Uniqueness of regular Haar up to scaling then gives equality.
