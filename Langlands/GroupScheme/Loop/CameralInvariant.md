# The characteristic invariant after cameral transport

`CameralFrameMap.vector_invariant` proves the invariant calculation used in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 3.5.4 (p. 45).
It uses the normalized cameral evaluation of the Kostant centralizer from
§2.4, Propositions 2.4.2 and 2.4.7 and Lemma 2.4.4 (pp. 33–37).

Take two parameters $c,d$ on a reduced test scheme, both regular on a common
dense set. Assume that the cameral cover is surjective and that the frame
map from the cover of $d$ to that of $c$ preserves outer frames. Use a
Kostant pair in good characteristic and a normalized root evaluation.
If a tangent of the section centralizer at $c$ maps to the section vector,
then the vector transported to the centralizer at $d$ has characteristic
$c$ everywhere.

A `FramedTest` is a geometric point with a frame above $d$ and a presentation
of its underlying test over the ground field. To obtain one over each point,
first choose an étale chart for the outer torsor and a point above the given
one. Pull back the cameral cover to that chart and use surjectivity to find
a point in the pullback. Passing to an algebraic closure of its residue
field supplies the geometric test. For a pair of maps agreeing on the tests
above the common regular set, their equalizer therefore has dense image.
Reducedness of the source and separatedness of the invariant base over the
ground scheme give equality.

Finally `chart` uses the representation of the relative Lie functor for the
twisted group. On each regular test `conjugateAt_geometric` identifies the
two tangent elements up to conjugation. Invariance of the descended
characteristic morphism and its section identity give the result by
`vector_invariant_of_conjugate` and the equalizer argument.
