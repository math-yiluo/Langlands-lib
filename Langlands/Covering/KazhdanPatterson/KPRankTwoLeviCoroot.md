# A Levi eigenbasis in the coroot coordinate

`LeviCorootData` places the mixed expansion `LeviLineExpansion` in the coordinate used for standard truncation. The complementary simple roots consist of the given root alone. Pairing the relative line with its coroot gives the real coordinate, and a self-conjugation acts on the parameter differently from the identity for the specified Levi projection.

`leviCorootData` assumes a single simple root at the minimal member, an index with empty root set, a commutative adelic Levi there, compatible Levi projections, a common maximal Iwasawa compact and a closed matrix representation of positive size. This is an internal refinement of `cutoffAtCoroot` that preserves the eigencharacters through the change of index.

First `rankOneMinimalPlancherel` uses the singleton root set to show that the only standard indices are the minimal and maximal ones. The orthogonal complement formula for two parabolics then gives the hypothesis on the packet space in `minimalPlancherel`. Next `MinimalPlancherel.leviAtIndex` identifies the empty index with the minimal member, uses the minimal reflection and applies `leviLineExpansion` with the commutativity hypothesis. Finally `corootPairing_eq` identifies the family coordinate with the one in `LeviCorootData`.
