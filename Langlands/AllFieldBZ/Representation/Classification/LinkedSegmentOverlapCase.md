# The map from the reverse overlap product to the replacement

For overlapping `[a,b]` and `[c,d]` with `a < c ≤ b < d`, the later segment
`[c,d]` is the first factor of the source product. `segmentSocleJacquetSplit`
identifies the upper normalized Jacquet module of the earlier socle at the
cut with the exterior tensor of the socles of `[a,c-1]` and `[c,b]`.
The identity geometric piece therefore has a union block given by the
product for `[c,d]` and `[a,c-1]` and an intersection block for `[c,b]`.

The reverse juxtaposed product on the union block surjects onto the socle
of `[a,d]`. The isomorphism `segmentSocle_nonempty_iso` identifies the
Jacquet factor for `[c,b]` with the supplied intersection block.
`OverlapConfig.exists_ne_zero_of_identityPiece` combines these maps with
the identity-cell quotient and first adjointness. The outer lemma
`exists_ne_zero_of_overlap` transports this nonzero map to the given
segment product data. This implements step (2) of Zelevinsky's
Proposition 4.6, printed p. 186.
