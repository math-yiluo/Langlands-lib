# Original characters on the modified Satake fibre

`KPTraceCoverData.CorrectedPlaces.fixedAt` requires a nonzero vector in a
summand fixed under the compact splitting through the modified embedding at
one outside place. `CorrectedPlaces.fiber` collects the genuine summands
with a simultaneous outside fixed vector, the specified central action and
the same modified Satake system as the ordinary index. This is the index
set in `CorrectedPlaces.wordIsolation`.

`CorrectedPlaces.character_eq` generalizes
`isotypicCharacter_eq_of_tameParameter`. Assume the uniformizer gives the
standard generators, both summands are genuine discrete with the same
central action, both satisfy `fixedAt` and the modified parameters agree.
The result identifies the isotypic distribution characters for the
**original** adelic embedding at this place.

For each summand take a local model from `exists_tameTraceModel`. Precompose
its action by the correcting automorphism. This preserves admissibility,
irreducibility and genuineness, and the modified representation has a
one-dimensional fixed space if that space is nonzero by
`kpTameSphericalFixedLine`. The fixed vectors in the summands imply
nonvanishing in the local models. The two modified models have the same
character of the centre by pulling back the common restriction along the
same automorphism. Their standard parameters agree by
`kpLocalSphericalParameter_eq`, so
`equiv_of_kpCoverStandardParameter_fixedCentre` gives an intertwining
isomorphism. Surjectivity of the correcting automorphism makes the same
map an intertwiner of the original models. This yields the character
equality with the original Haar measure.

`CorrectedPlaces.character_and_lift_on_fiber` applies the result at each
outside place to any two members of the fibre, using
`kpTraceSatakeFamily.fiber_iff`. Character separation then transports the
isotypic part of a finite-place global lift from the first summand to the
second, keeping the two local representations in the lift. This propagation
is conditional on a lift for the first summand.
