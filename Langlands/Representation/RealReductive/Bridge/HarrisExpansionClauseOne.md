# Tempered terms of the expansion of a Harris representation

Module `Langlands.Representation.RealReductive.Bridge.HarrisExpansionClauseOne`.

The tempered terms `Q i` of `HarrisCommonBasicTraceExpansionStatement` (module
`Langlands.Shimura.PEL.HarrisCommonBasicTraceExpansion`) must be Harris representations that
are tempered for the given Haar measure of the norm-one group, have central character `χ⁻¹`,
and share with `P` the scalar actions of the enveloping centre. The general theory produces
tempered Hilbert representations of `harrisSimilitude D C` with a given infinitesimal
character. This module realizes them as Harris representations with these properties. The
content is internal to the Library.

## Results

- `RealRepresentation.isTempered_of_isHaarMeasure`: temperedness of a Harris representation does
  not depend on the Haar measure of the norm-one group. Two Haar measures differ by a positive
  scalar (`Measure.isMulLeftInvariant_eq_smul`), and the `L^p` conditions are invariant under
  scaling the measure.
- `exists_realRepresentation_of_tempered`: an irreducible Hilbert representation of the
  similitude group on a separable space, admissible for the maximal compact subgroup, tempered
  for one Haar measure of the zero group and with central character `ω`, is realized in any
  universe by a Harris representation `Q` through an intertwining isometric equivalence. `Q` has
  the traces of the representation (with the norm-one Haar measure carried to the zero group),
  is tempered for every Haar measure of the norm-one group, has central character `ω`, and the
  positive scalars act on it by a character. Proof: `exists_realRepresentation_transfer`, then
  move the Haar measure of the zero group to the norm-one group through
  `normOneZeroGroupEquiv` and apply the previous item.
- `exists_realRepresentation_of_isometricConstituent`: if moreover the representation embeds by
  an intertwining isometry into a Hilbert representation realizing a `(𝔤, K)`-module with
  infinitesimal character `ξ`, then `Q` also has a nonzero finite part on which the Harris
  enveloping centre acts through `ξ ∘ harrisEnvelopingCenterMap`
  (`RealRepresentation.lift_center_eq_of_isOfHilbertRepresentation`, applied to the composite of
  the embedding with the inverse of the realization).
- `RealRepresentation.lift_eq_smul_one_iff_of_center_eq`: two Harris representations with
  nonzero finite parts on which the Harris enveloping centre acts through the same scalars
  `ζ z` satisfy the same scalar conditions `lift Q.lie z = c • 1 ↔ lift P.lie z = c • 1` for
  every central `z` and every `c`.
