# Concatenation of blow-up sequences: empty centers, strict transforms, disjointness at the end

Module `Hironaka.Scheme.BlowUpSequence.ConcatTransforms`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`noEmptyCenters_concat` propagates the no-empty-center condition from the two sequences to their concatenation. `strictTransformSeq_concat_last` obtains the final strict transform by applying the two strict-transform recursions successively and transporting from the final scheme of the second sequence. The proofs recurse on the first sequence, using its first strict transform as input to the tail. `disjoint_cosupp_concat_iff` compares disjointness of the terminal weak-transform order-at-least-`m` locus and the strict-transform support with the same condition after applying the two sequences separately. It is a transport of a disjointness condition, not an assertion that the two loci are always disjoint.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/ConcatTransforms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
