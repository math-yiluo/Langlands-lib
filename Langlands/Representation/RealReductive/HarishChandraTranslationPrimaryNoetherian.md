# Irreducibility of translation from a primary round trip

`GKModule.HasPrimaryRoundTrips T F χ ψ hR` requires each irreducible quotient
of `T` to have only its own constituent type in the round trip. The round trip
first translates by the contragredient of `F` to the block at `ψ`, then translates
by `F` to the block at `χ`.

The adjunction argument comes from Knapp, *Representation Theory of Semisimple
Groups* (1986), Lemma 10.49 and the proof of Theorem 10.50. The ascending chain
condition gives a maximal proper stable subspace of a nonzero translation. Its
irreducible quotient supplies a nonzero intertwiner, and adjunction embeds the
original irreducible into the reverse translation of the quotient. Translation
preserves injections, so the common constituent type of the round trip is also
the common constituent type of the original translated block.

`GKModule.isIrreducible_translation_of_compactHighestWeight_finrank_one`
applies this argument to an admissible irreducible with scalar central action.
Finite generation of its translation gives the ascending chain condition, and
the one-dimensional compact highest-weight space both proves nonvanishing and
forces irreducibility once the round-trip condition is supplied.
