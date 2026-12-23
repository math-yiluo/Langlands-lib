# Direct restriction of framed torsors and pairs

For the gluing construction in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §4.15, pp. 84–85, the objects on the open and on a disc may be
torsors or torsors with a field. This module constructs the restriction
data of `DiscRestriction` for both types of object, with an arbitrary
associated target for the field.

Let `G` be a group scheme over `S`, and `Z` a `G`-object over `S`.
`torsorRestrictions` uses the actual pullbacks of an fppf `G`-torsor `P`.
For a map of schemes over `S`, the comparison identifies an iterated
pullback with the direct one after the prescribed change of group.
The proof of coherence projects both composites to `P` and to the base,
then applies uniqueness for the pullback. `pairComparison` checks that
the same isomorphism preserves the pulled-back equivariant map by
projection to `Z`. The composition identity for `pairRestrictions` now
follows by faithfulness of forgetting the map.

For `i : K ⟶ U` and `j : K ⟶ D` over `S`, `directTorsor` and `directPair`
use the object on `D` obtained directly from `S`. Their frames are the
restriction along `i` of the specified open frame followed by the comparison
through `U` and the inverse comparison through `D`. `directPair_hom`
identifies the underlying torsor map, and `pair_transition` verifies the
compatibility needed for the two-piece patch of a global pair.
