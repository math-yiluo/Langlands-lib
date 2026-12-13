# Embedding a product of heads into a cuspidal word

`Heads d` says that every block is a head of its segment. `Ordered d` says the segment means are antitone in block order. The embedding uses only `Heads d`.

This adapts `SegmentProductCuspidalMembers` and `SegmentProductCuspidalEmbedding` to the opposite endpoints of segments. Use the same `memberRefinement` of the product shape. Each flattened block comes from a pair consisting of a segment position and an inner position. The inner position is reversed in `memberFamily` and in the twists forming `memberRepresentatives`. Ranks are unchanged. Reindexing each inner sum by `Fin.revPerm` shows that the resulting word still has exactly `d.multisegment.cuspidalContent`, with multiplicities.

`memberInducedIso` uses `orderedProductRegrouping` to identify induction of the word with induction of the decreasing segment products. The equality of indices after flattening and unflattening supplies the rank transports. For each prescribed base representative, `segmentOppositeEndpoints` realizes the head of the increasing product as the socle of the decreasing product. The induced map of these block injections is injective. Composing with the inverse regrouping isomorphism gives `wordEmbedding` into the prescribed word. `headSupport` packages this map with its content as `EmbedsCuspidal`.
