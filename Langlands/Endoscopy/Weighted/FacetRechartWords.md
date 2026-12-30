# Matching signs and leading terms along a common word

`Rechart.paired_coboundary` computes the action of the two coboundaries in `Chart.PairedTransporters` on the ambient charts. It returns a common lattice action in `leviWeyl D S` and matching graded multipliers on every ambient root line.

## Pinned words

`Presentation` records the choices in `Chart.FromWords` together with invertibility of the Weyl group order in the separable closure. `weyl_isUnit_of_good` derives this from the prime and rank bounds. `PinnedWord.word_conj` gives the torus formula for a word and `PinnedWord.word_toral` gives the corresponding character evaluations on dual numbers. Uniqueness of a tangent with those evaluations identifies the transformed toral coordinate. The two character actions agree by `simpleWord_transport` since each simple index represents the same root in the two charts.

Fix a word $l$ and an input root $a$. The Weyl word sends $a$ to some $b$. Write $v_a$ and $v_b$ for their defining words. Then $l v_a$ and $v_b$ send their respective starting simple roots to the same weight. The Cartan integers in the two charts agree by `words_pairing`. Applying `PinnedWordSign.pinnedWordSign` to the two expressions gives a single integral sign relating the resulting vectors in each field. After embedding the vectors in their charts this gives the root-line clause of `Paired`, with matching degree-zero scalars.

## From words to the coboundary

For a reflection lift in the subgroup, `Presentation.lift` uses `Rechart.lift_eq` to write its image as the conjugate of a coroot correction times a simple lift. The reciprocal tangent scales still match. The paired actions of a word, its inverse, the coroot correction and the simple lift therefore compose. `word_reflection` identifies the character action with the reflection in the specified subgroup root.

`Chart.NormalizedBy` allows the presentations to live in larger charts. The proof composes the subgroup inclusions, computes there, and restricts the result to the original ambient charts. Induction on the common list gives the Weyl product, with each factor in the generating set for `leviWeyl D S`. The empty list gives the identity. Finally the subgroup torus factors lift to the ambient chart tori with every character value preserved. Their paired action contributes the identity on the lattice and the specified character multipliers on the lines.
