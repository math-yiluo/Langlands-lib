# Orbital measures along a family of matches

`OrbitMeasure.packed` pairs the stabilizer subgroup with the orbital
measure data on that subgroup and its left quotient. The dependent pair
allows equality in the form used by [`Source.FullTrack`](FullTrack.md).
This construction and the comparisons below are derived from the
[component convention](Centralizer.md) and [matching measures](MatchingRows.md)
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.3 p. 5 and I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

`OrbitMeasure.eq_of_dh` uses uniqueness of compatible quotient measures
for a fixed ambient Haar measure and a fixed subgroup Haar measure.
Thus a measure preserving identification acting as the identity on the
ambient elements gives equality of the pairs for equal subgroups.
`Components.packed_eq` applies this to the passage from neutral to full
centralizers. After identifying the neutral data and the full subgroups,
pull back the neutral Haar measure by the inverse of the canonical
subgroup equivalence. Both intermediate measures are this same pullback.
The real Weil formula with counting measure then gives identical integrals
on all compactly supported continuous real functions on the full subgroup.
This determines its Haar measure, hence also its orbital measure data.

For a nonarchimedean local field of characteristic zero, take two regular
matches with [common conjugators](NormFamily.md) in one `LocalMatching`.
`LocalMatching.neutral_eq` first verifies membership in the two matching
loci by extending the regular models to the algebraic closure. The target
neutral subgroups agree, and `StableSpace.tori` at the identity makes the
identification measure preserving. The [matching maps](MatchingVolume.md)
agree under the two identity identifications by `SameConjugators.value`.
The [local volume comparison](LocalVolume.md) now identifies the two
source neutral measures. `LocalMatching.full_eq` combines this with equality
of the full subgroups and the component argument above. The result concerns
the orbital measures, leaving the orbit maps and discriminants free to vary.
