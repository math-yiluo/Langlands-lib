# Parity at an auxiliary place with one isolated constituent

Arthur's Proposition 7.2.1(iii)(b), p. 397, singles out a place where
another choice of simple datum must have the same dual group. The proof
on p. 400 uses a place distinguishing one rank-one parent when such
parents occur. Mok's Proposition 8.3.1(iii)(b), p. 237, has the related
condition at each auxiliary place, including the embedding. Both clauses
apply in the case of multiplicities one at the global level.

`LateParityStatement` gives the parity test `AuxiliaryPlace.UniqueParity`
used by `PacketTable.SimpleLifts.Places`. It concerns the standard image.
For every matrix representative of the auxiliary key, every parity for
`Index.standardAction` must equal `Index.standardParity`. This only
rules out opposite parity. Identifying the underlying groups, embeddings
or data from the standard image requires their own classification results.

`AuxiliaryPlace.Spanning` supplies a representative of the key and
injective intertwining maps into it from the matrix blocks of all the
good occurrences. Their images span. Each block is irreducible and
has the specified standard parity. Equivalent matrix representations
must be equivalent in the table. These hypotheses concern the actual
representations, beyond the trace test `PacketTable.Presents`.

If some parent has an isolated occurrence, no other occurrence is
isomorphic to that one in the table. A nondegenerate invariant pairing
on the whole space must restrict nontrivially to this occurrence. Indeed,
the given block pairing identifies every cross pairing with an
intertwining map, which is zero for the other blocks by Schur's lemma.
Proportionality of invariant pairings on the isolated irreducible then
forces the ambient sign. Repetitions among the remaining blocks are
allowed. This argument applies place by place and does not rely on a
choice of packet occurrences.
