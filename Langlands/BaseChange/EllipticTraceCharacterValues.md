# Character values from finite elliptic trace identities

`exists_ellipticCharacterValues_of_traceSum` takes a linear identity of
distribution characters on regular elliptic tests and obtains the same
identity for character values at each regular elliptic element. It applies
to a finite family of irreducible admissible representations and an
irreducible admissible reference representation, with independent carrier
universes. The trace identity uses one Borel Haar measure.

The proof chooses a character value for each representation at each
elliptic point using `ordinaryRegularSemisimpleCharacterValues_charZero`. At
a fixed point it intersects the finitely many family neighborhoods of
local constancy with the open elliptic locus. On tests supported in that
intersection the distribution identity shows that the weighted sum of the
family values is a local value for the reference distribution. The lemma
`HasLocalValue.unique` identifies it with the chosen reference value by
testing a compact open neighborhood of positive Haar measure.

The passage from a distribution to its locally constant values uses
Harish-Chandra's *A submersion principle and its applications* (1981),
§4, Corollary, printed pp. 99–100, through the Library's ordinary
regular character value theorem.
