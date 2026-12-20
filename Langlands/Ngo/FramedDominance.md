# Schematic dominance in étale frames

This is a descent argument for the regular orbit used in the comparison of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, Lemma 2.1.1.
The base of the outer twist can have nilpotents. A statement about the
closure of a set of points would lose information about functions on that base.

`schematicDominance_of_etaleCover` tests a quasi-compact morphism on an étale
cover of its target. Each pullback factors through the pullback of the closed
immersion of the scheme-theoretic image. Schematic dominance forces the
kernel of the latter immersion to vanish. Hence it is an isomorphism, and
`RelativeLevi.property_of_etaleCover` descends that property. The original
image is therefore the whole target.

For a `FramedMap`, `target_cartesian` uses naturality and bijectivity on
points to show that the universal point in a frame presents the target as a
pullback of the split target over the frame domain. If the base map is flat,
the projection to the split target is flat because the frame domains are
étale over the new base. In `FramedMap.dominant`, flat base change preserves
schematic dominance of the quasi-compact split map. `FramedMap.pullbackIso`
identifies these pullbacks with the pullbacks of the twisted map. Étale
descent then gives schematic dominance of the latter, assumed quasi-compact.
