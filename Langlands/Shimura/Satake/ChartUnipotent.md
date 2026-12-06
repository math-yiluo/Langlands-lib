# Proof of the chart unipotent subgroup properties

The proof uses the formula for the diagonal projection, which preserves the
multiplier and takes the diagonal part of each matrix. Lower entries, diagonal
entries and the multiplier are continuous, so imposing their equations defines a
closed subgroup. The subgroup inclusion is a closed embedding, which pulls the
compact chart level back to a compact subset of the subgroup. Continuity pulls
back its openness.

For the zero slice, choose a Borel representative by Iwasawa decomposition.
Its diagonal part has valuation zero and belongs to the chart level by
`torusValAux_spec`. Multiplying on the right by the inverse of that diagonal
part gives a unipotent representative of the same coset. Conversely the
diagonal projection of a unipotent representative is the identity, whose
valuation is zero.
