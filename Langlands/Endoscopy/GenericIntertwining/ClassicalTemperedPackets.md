# Tempered packets in lower degree with the component criterion

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), Theorem 1.5.1 (b), p. 42
  (PDF p. 58): for a bounded parameter `φ` the elements of `Π_φ` are tempered and
  multiplicity free, and the map from `Π_φ` to the characters of `S_φ` is bijective for
  nonarchimedean `F`. §2.3, p. 80 (PDF p. 96): the proof of Proposition 2.3.1 assumes this
  for the groups `G_-` of lower degree.

## Definitions

- `ComponentTemperedSubset B x : Prop`, for a packet table `B` and a key `x`: the conjunction
  of `PacketTable.TemperedSubset B x` with `LocalGroup.ComponentTempered` in place of
  `LocalGroup.Tempered` (module `Langlands.Endoscopy.Classification.LocalPacketTemperedness`).
  Every class in the support of the packet of `x` is component tempered. The map
  `toSupport` from occurrences to the support is bijective. Some character labeling of the
  support agrees with the pairing on every occurrence.
- `componentTemperedSubset_iff_temperedSubset` (theorem): if the group of `x` is not
  `AbelianIndexTwo` (an identity component of index two that is commutative), then
  `ComponentTemperedSubset B x ↔ B.TemperedSubset x`. The proof rewrites with
  `LocalGroup.componentTempered_iff_modCenter`.
- `ComponentTemperedPacketsBelow L N : Prop`, for a local system `L` and `N : ℕ`: for
  every index `H` with `H.degree < N` and every tempered parameter `φ` of `H`,
  `L.Character H φ` holds and so does `ComponentTemperedSubset (L.table H.extension) (H.key φ)`.

## Notes

- `TemperedPacketsBelow` in [ClassicalPacketOccurrence](ClassicalPacketOccurrence.md) uses
  `PacketTable.TemperedSubset`, whose first conjunct is temperedness with the full centre.
  For the split `O₂`, whose centre is finite, the module `LocalPacketTemperedness` uses
  unitarity instead (`componentTempered_iff_unitary`). `ComponentTemperedPacketsBelow` is
  the form of the lower-degree hypothesis with that criterion.
- The character relations `L.Character H φ` are stated relative to the principal and
  endoscopic data of `L`, which the predicate leaves unconstrained.
