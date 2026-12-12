# Common composition factors under translation to a wall

The image of a covering pair of stable subspaces under an injective intertwiner is a covering pair. Every intermediate subspace lies in the range of the intertwiner, so pulling that subspace back would contradict the original cover. The induced equivalence on subquotients shows that the common composition factor condition descends along injective intertwiners.

`GKModule.roundTripTranslation` first translates `S` from `χ` to `ψ` by the contragredient of `F`, then translates from `ψ` back to `χ` by `F`. For a nonzero finite-length translation, the ascending chain condition gives a maximal proper stable subspace and hence an irreducible quotient `S`. Translation adjunction embeds the original irreducible module into the reverse translation of `S`. Translation preserves this injection, so the module translated to the wall embeds into the round trip of `S`. If the round trip has all simple subquotients equivalent to `S`, the same holds for the module translated to the wall.

This is the algebraic implication used in Knapp, *Representation Theory of Semisimple Groups* (1986), Lemma 10.49 and the proof of Theorem 10.50, printed pp. 382–383. The round-trip composition factor condition is an input.
