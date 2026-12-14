# Uniqueness of the covering representation at fixed central character

`Langlands.KazhdanPatterson.kpCoverLiftUniqueness` proves the covering side of
Zou's Remark 3.2 in *Local metaplectic correspondence and applications* for
the Kazhdan–Patterson cover of $\mathrm{GL}_r(F)$.

The proof applies `kpCoverLiftUniqueness_of_starCharacterDetermination`.
For each $x$ with $x^n$ regular semisimple, this reduction uses the linear
character values supplied by the first lift in both instances of Zou's
formula (3.2). Uniqueness of the character values of the common linear
representation gives the same sum in both formulas. Dividing by the nonzero
Weyl factor at $x^n$ gives a common character value at the star lift of $x$.

The theorem `kpStarCharacterDetermination` turns agreement at all these
star lifts, together with the common central character, into an isomorphism
of the two genuine representations.
