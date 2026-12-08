# Invariance identities on the compact-finite Levi product

A sesquilinear pairing on the compact-finite Levi products is determined by its values on pairs of pure products. `leviPairing_eq_on_span` extends an equality by the spanning property in each argument.

Simultaneous right translation by block compact elements sends pure products to the products of the translated block vectors. The product formula for the pairing then gives `leviPairing_compact` from the invariance of the factor pairings.

For a real infinitesimal direction in one block, the partial right derivative sends a pure product to the pure product with that block vector differentiated. `leviPairing_skew_coordApply` follows by factoring out the unchanged pairings in the other blocks and applying skewness in the differentiated block. The equality extends to the spans, where the ambient linear extension of the block derivative has the prescribed values.
