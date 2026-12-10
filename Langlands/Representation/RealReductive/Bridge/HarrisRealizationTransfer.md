# Harris representations realizing Hilbert actions of the similitude group

Module `Langlands.Representation.RealReductive.Bridge.HarrisRealizationTransfer`.

The Library has two descriptions of representations of the Harris similitude group: Harris
representations `RealRepresentation D C` (with traces on the norm-one group `G₁`) and Hilbert
representations of the linear real reductive group `harrisSimilitude D C` (with traces on its
zero group). This module passes between them with all the data the common basic trace
expansion needs. The content is internal to the Library.

## Results

- `RealRepresentation.hasTrace_iff_hasTraceOn`: the trace `P.HasTrace μ f c` of a Harris
  representation is, by definition, the trace of its action on the norm-one subgroup.
- `exists_realRepresentation_transfer`: an irreducible Hilbert representation `π` of
  `harrisSimilitude D C` on a separable space, admissible for the maximal compact subgroup, is
  realized in any universe by a Harris representation `P` through an intertwining isometric
  equivalence `e`. The realization has the same traces (the Haar measure `μ` of `G₁` is carried
  to the zero group by `normOneZeroGroupEquiv`, `hasTraceOn_map_normOneZeroGroupEquiv_iff`), the
  same temperedness (`isTempered_map_normOneZeroGroupEquiv_iff` and
  `IsTempered.of_linearIsometryEquiv`) and the same central characters
  (`hasCentralCharacter_of_linearIsometryEquiv`), and the positive scalars act on it by a
  character (`exists_positiveScalarCharacter_of_cartanAdmissible`). The realization itself is
  `exists_harrisRepresentation_of_separableHilbert`.
- `splitCharacterOfCenter D C χ`: the restriction of a character `χ` of the centre of `G` to
  the split component of `harrisSimilitude D C`, which is central
  (`harrisSimilitude_splitComponent_le_center`).
- `RealRepresentation.exists_expansionInput`: the input of the general character expansion for
  a Harris representation `P` with central character `χ⁻¹`: a character of the positive scalars
  on `P`, and an isometric model `π` of the Hilbert representation of `P` in the universe
  `max w h`, which is irreducible (`IsTopologicallyIrreducible.of_linearIsometryEquiv`),
  admissible for the maximal compact subgroup (`isAdmissible_of_linearIsometry` and the
  representation clause of `harrisSimilitudeRepresentationBridge`), has central character `χ⁻¹`,
  and on whose split component the action is the inverse of `splitCharacterOfCenter D C χ`.
  The Hilbert space of `P` is separable (`separableSpace_of_isTopologicallyIrreducible`), so the
  universe lift `HilbertRepresentation.exists_lift` applies.
