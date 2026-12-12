# Infinite places in split tensor coordinates

The canonical completed tensor equivalence identifies \(k_v\otimes_k L\)
with the product of the fields \(L_w\) for \(w\) above \(v\). A chosen split
isomorphism with \(k_v^l\) therefore gives an algebra map from \(k_v^l\) to
each \(L_w\). Such a map to a field is coordinate evaluation followed by
the completed inclusion. The inverse images of the coordinate idempotents
show that the evaluations give a bijection of indexing sets.

`splitInfinitePlaceAboveEquiv` selects this bijection. The product
equivalence surjects onto each \(L_w\), so the completed inclusion is
surjective and has degree one. The infinite-place multiplicity formula
then gives \(w\) real when \(v\) is real.

`splitInfinitePlaceEquiv` combines these bijections over the base places
using restriction of places. `isTotallyReal_of_splitInfinitePlaces`
deduces total reality of the extension from splitting over a totally
real base. These results follow from `infiniteTensorEquiv`, the
coordinate evaluation lemma `exists_eval_of_algHom_pi`, and
`InfinitePlace.mult_mul_finrank`.
