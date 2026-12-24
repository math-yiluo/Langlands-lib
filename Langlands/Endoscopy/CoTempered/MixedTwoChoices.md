# The two constituents of the new pair

`MixedTwoChoicesStatement` gives the splitting used at the mixed endpoint of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, pp. 132–137. It implements the two choices of component character for a new pair of blocks in Lemma 7.1.3(3), directly on the index set of the upper packet.

Let $\sigma$ be a tempered member in a fixed family and suppose $(b,d)$ is absent from its parameter. Fix a tempered good packet with parameter obtained by adding two copies of $(b,d)$. The family contains all its occurrences. Assume its pairing is surjective and that the labels agree exactly on equal blocks, with one direction supplied by `MixedTable.Fiber`. Also assume the family readings `MixedTableScope.Reads`, separation by generators, and the bounded induction and derivative laws of `InitialBounded.Segment`.

Then the full induction of $\sigma$ is the sum of two distinct irreducible classes of this packet, each with multiplicity one. Their pairings at the new generator are opposite. The induction here is the operator on the natural Grothendieck semigroup. The assertion concerns its class and requires no choice of embeddings of summands.
