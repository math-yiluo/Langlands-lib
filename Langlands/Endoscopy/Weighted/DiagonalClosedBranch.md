# Tame branches at all closed points of a diagonal model

For a diagonal model in prime characteristic $p$, `closedBranch_nonempty` realizes each closed point $Q$ on either chart of the cover over a local field. The structure `ClosedBranch` packages the local field, compatible ground field maps, finite unramified quotient and realization. Its `toBranch` uses the degree of the point downstairs.

Indeed, take the unramified extension of the original local field of degree equal to this lower residue degree. It has the required characteristic and residue cardinality by the model's cardinality formula and `closed_card`. Apply `exists_closedLocal` there. The resulting local quotient has order the deck order $r$. This is prime to $p$ by `deck_card_unit`, giving `ClosedBranch.tame`.

For transverse sections, `ClosedBranch.simple` bounds the valuation of their reduced discriminant by one at every such branch on the first chart away from its marked fibre. The parameter defining that fibre lies outside $Q$, so its valuation is zero by integrality and the centre formula. The invariant uniformizer has valuation one. These are the two local conditions in `Transverse.valuation_le_one`, which applies to the chart map of the realization.
