# Infinitesimal characters of Harris representations from Harish-Chandra modules of the similitude group

Module `Langlands.Representation.RealReductive.Bridge.HarrisInfinitesimalCharacterTransfer`.

A Harris representation `P : RealRepresentation D C` carries its own Lie algebra action
`P.lie` of the complex Lie algebra `D.complexLieAlgebra` on its finite part. The general theory
states infinitesimal characters for Harish-Chandra modules of the linear real reductive group
`harrisSimilitude D C`, whose complexified Lie algebra is identified with
`D.complexLieAlgebra` by `harrisSimilitudeComplexLieEquiv`. This module transfers scalar
actions of the enveloping centre from the second setting to the first. The content is internal
to the Library.

## Results

- `smul_one_eq_smul_one_iff`: on a nonzero module, `a • 1 = b • 1` exactly when `a = b`.
- `exists_ne_zero_mem_of_dense`: a dense set in a nonzero `T₁` space has a nonzero element.
- `harrisEnvelopingCenterMap D C`: the centre of `U(D.complexLieAlgebra)` mapped to the centre
  of the enveloping algebra of the similitude group, through the enveloping algebra map of
  `harrisSimilitudeComplexLieEquiv` (`envelopingHom_mem_center`).
- `RealRepresentation.lift_center_eq_of_hasSpecifiedInfinitesimalCharacter`: if the
  Harish-Chandra space of the Hilbert representation of `P` is its finite part, and a
  Harish-Chandra module structure on it agrees with `P.lie` through
  `harrisSimilitudeComplexLieEquiv`, then a specified infinitesimal character `ξ` of that
  structure gives `lift P.lie z = ξ (harrisEnvelopingCenterMap z) • 1` for every central `z`
  (`lift_eq_smul_one_of_intertwines`, applied to the inclusion of the finite part).
- `RealRepresentation.nontrivial_finitePart_of_harishChandraSpace`: under the same hypothesis on
  the Harish-Chandra space, the finite part of `P` is nonzero, since the Harish-Chandra space is
  dense (`dense_harishChandraSpace`) in the nonzero space of the irreducible `P`.
- `RealRepresentation.lift_eq_smul_one_iff_of_eq`: if a central element acts by the same scalar
  on the nonzero finite parts of two Harris representations, then it satisfies the same scalar
  conditions on both.
- `RealRepresentation.lift_center_eq_of_isOfHilbertRepresentation`: let the positive scalars act
  on `P` by a character, and let `P` embed by an intertwining isometry into a Hilbert
  representation of the similitude group that realizes a `(𝔤, K)`-module with infinitesimal
  character `ξ`. Then the finite part of `P` is nonzero and the enveloping centre acts on it
  through `ξ ∘ harrisEnvelopingCenterMap`. The Harish-Chandra module structure on `P` and the
  identification of its Harish-Chandra space with its finite part are those of the
  representation clause of the similitude bridge (`harrisSimilitudeRepresentationBridge`); the
  infinitesimal character passes to that structure along the embedding by
  `GKModule.hasSpecifiedInfinitesimalCharacter_of_linearIsometry`.
