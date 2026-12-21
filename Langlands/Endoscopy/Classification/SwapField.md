# Common twists in the field realization

A character used for an ordered factor has to act on all its blocks through
one Weil character. `SwapCatalog` expresses this as `CommonTwist`. This
module proves that the property passes to the field realization used to
exchange the two special linear groups. This is an internal change of
coordinates for the ordered factors of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §1.6(2), p. 22, and the proof of (ECR2) in Theorem 5.4.1,
pp. 102–103.

Fix a key `x` and two block models `M` and `N`. The map `changeWeil` goes
from the Weil group of `M` back to the group of `x`, then forward to the
group of `N`. The same map works for every block. Given continuity of its
inverse, `transport_block` identifies the transported Arthur class with the
class in `N`. For each block the intertwiner is the inverse of the linear
identification for `M` followed by the one for `N`. Evaluating on a Weil
element from the key cancels the two changes of coordinates, with both
special linear arguments left arbitrary.

`transport_twists` precomposes the common character and its continuous
realizations with the inverse Weil map. Its surjectivity leaves their ranges
unchanged, preserving compactness of the closures. Transporting the equality
of classes together with their dimensions gives the twist identity for `N`.

For `StarFieldModels`, agreement with the base homeomorphism identifies the
map to the ambient Weil group with the composite of the ground inclusion and
the base map. The ground inclusion is the identity or a subtype inclusion.
Both induce the given topology, so the bijective field identification has
continuous inverse. Thus `field_twists` requires only continuity of the
forward Weil map of `M` at `x` in addition to the twist identity for `M`.
For an `OrdinaryCatalog` this map is the identity. For a quadratic Weil
catalog the theorem uses `commonTwist_quadratic` and retains the continuity
hypothesis on the chosen block model.
