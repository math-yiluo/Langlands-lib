# Base change of the Abel difference map

`hilbertPresheafIsoOfIsPullback` identifies the Hilbert functor of the
base-changed scheme with the restriction of the original Hilbert functor.
It pulls ideal sheaves back along the canonical isomorphism between the two
iterated pullbacks. The induced square on the closed subschemes transfers
finiteness, flatness, local finite presentation and rank. Naturality follows
from functoriality of ideal pullback and the naturality of the iterated
pullback isomorphism.

For a smooth curve, pulling back the dual of an invertible Hilbert ideal
gives the dual of the pulled-back ideal. This gives
`pic_map_abelClass_of_isPullback`. Pullback also commutes with tensor
product and inversion in the Picard group. The resulting equality for
divisor differences passes to the degree-zero Picard functor by the
compatibility of its base-change isomorphism with sheafification.

`exists_curveAbelDifferenceMap_baseChange` transports both representations
along the adjunction between composition and pullback in the slice
categories. Evaluating at the two projections of the base-changed Hilbert
product gives the base-change equality for the Abel difference map. The
comparison of the two product objects is the canonical isomorphism because
the pullback functor is a right adjoint.
