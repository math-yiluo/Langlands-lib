# Direct restriction at a mark of the curve

The product in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, pp. 84–85, takes a separate modification at each mark. This module
computes the framed restriction in `FamilyDiscIndexed` by applying
`DiscRestriction` and `DiscRestrictionPairs` to the actual diagrams of
formal discs.

Take a smooth separated curve over a perfect field with a finite set of
closed marks and chosen coordinates, and a test algebra over the field.
On the resulting curve family let `G` be an affine flat group scheme
locally of finite presentation. For a global `G`-torsor with a frame
on the complement, `torsorDisc` identifies the indexed framed restriction
at each mark with the pullback to the individual disc. Its frame uses the
open frame on the puncture and the canonical comparison between the two
pullbacks of the global torsor there.

For an affine `G`-object `Z`, `pairDisc` gives the same comparison for a
torsor with a `G`-equivariant map to `Z`, in the category retaining that
map. In both cases the isomorphism on the disc compares the direct
pullback with the one through the disjoint union of the discs. The
compatibility square on the puncture is `split_transition` precomposed
with the restriction of the open frame. The hypotheses above support
the gluing equivalences. No regularity of a field is used in this
comparison.
