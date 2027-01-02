# Twisted comparison of the two tame normalizers

`facetNormalizerComparison` proves `FacetNormalizerComparisonStatement` by
applying `comparison_of_generators` to `facetCoverGenerators` twice, once
at the universe of each field. The proof uses
one integral basis of the coroot span for both covers. This choice identifies
the indexing sets for their torus coordinates even when the two local fields
live in different universes.

From the two systems of generators, `CoverComparison.signs` gives the same
root-line signs and compatible squares. `CoverComparison.link_exists` then
constructs a subgroup of the first cover and a homomorphism from it to the
second. It sends the tame torus coordinates through leading transfer and
matches the reflection lifts. The subgroup contains the full required
preimage by `CoverComparison.tame_normalizer`, since it contains the torus
values and every lift.

The supplied cover hypotheses give smoothness on both sides. With the common
transport data, `CoverComparison.correction` produces a locally constant
cocycle in the second principal torus. This cocycle is trivial on wild inertia
and conjugates the second Galois action to the transported action on the
comparison image. Finally `CoverComparison.paired_link` applies to its value
at each Galois element. The resulting paired words for the right-corrected
image and for the inverse pair give the two required normalizer conditions.
