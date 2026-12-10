# A contracting diagonal with injective Iwahori compression

`exists_orderedDiagonal_compressedAction_pow_injective` constructs a diagonal
whose entries have strictly increasing multiplicative valuations and whose
every nonnegative power has injective compression on the standard Iwahori
fixed space of a smooth complex representation. The construction implements the
Iwahori invertibility used in Borel's comparison with the Jacquet module
(*Inventiones Mathematicae* **35** (1976), Lemma 4.7, p. 248).

For a coordinate cut, the diagonal step multiplies each late coordinate by the
inverse of a uniformizer and leaves the early coordinates fixed. The
corresponding power of the weighted cyclic rotation is the inverse diagonal
step times a permutation matrix. Conjugation by the rotation preserves the
Iwahori, so the step compression factors into the action of an inverse
rotation and compression by a finite permutation. Both are injective.

The two-block factorization writes an Iwahori element as an upper rectangular
unipotent factor followed by a block diagonal factor and a lower rectangular
unipotent factor. A weakly ordered diagonal conjugates the first factor into
the Iwahori. Conjugating the other factors by the inverse of the cut step
preserves the block diagonal factor and multiplies the lower corner by the
uniformizer. The compression multiplication lemma therefore composes the
compression operators when adjoining a cut step to a weakly ordered diagonal.

Using each cut between consecutive coordinates gives the diagonal with entries
\(\varpi^{-i}\) at coordinates \(i=0,\ldots,m\). Each intermediate diagonal is
weakly ordered. Repeating the cuts proves injectivity for every power, starting
with the identity compression.
