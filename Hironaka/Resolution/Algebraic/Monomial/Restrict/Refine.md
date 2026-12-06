# Refinement: the transport lemmas and the extension across a blow-up

Module `Hironaka.Resolution.Algebraic.Monomial.Restrict.Refine`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a combinatorial refinement `Refines ρ Y L`, `card_image`, `total_image` and `labelTuple_image` show that each face has the same size, exponent sum and sorted label tuple as its image. Since every parent face lifts, `star_iff` identifies the face-order bounds in the two states. `choice_eq` then identifies the refining state's choice with the nerve faces mapping into the parent choice; `choice_image` gives the converse image equality.

`Refines.blowUp` propagates the refinement when the source center consists of nerve faces and is the full set of lifts of the corresponding parent center. The new component of a lifted face maps to the new component of its image. The proof checks the inherited data on old components and the new exponents from equality of face totals, then lifts and projects both kinds of updated nerve face. Injectivity is required face by face, not across all components.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Restrict/Refine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
