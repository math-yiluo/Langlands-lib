# The vocabulary of the algebraic main theorems

Module `Hironaka.Scheme.Resolution.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`AlgScheme` consists of finite-type separated schemes over a field k. The full subcategory `ReducedEquidimensionalScheme` requires reducedness and that the smooth locus have a single relative dimension. A `Triple` is a smooth algebraic scheme of fixed relative dimension, a stalkwise nonzero ideal and an ordered SNC divisor family. An `EmbeddedPair` instead specifies a reduced closed subscheme. Morphisms of triples or pairs require the indicated ideal and boundary data to be inverse images; composition uses functoriality of inverse image.

A `BlowUpSequenceFunctor` assigns a sequence to each object with an underlying algebraic scheme. The separate predicate `CommutesWithSmoothMorphisms` requires exact pullback under smooth surjections and pullback with empty centers erased under general smooth maps. For embedded pairs the latter clause of `CommutesWithSmoothMorphismsMeetingComponents` assumes that the image meets every component of the embedded subscheme. `CommutesWithChangeOfFields` requires exact pullback in the specified field-base-change squares in characteristic zero. The closed-embedding predicate for triples requires pushforward compatibility only for empty boundaries.

`IsResolution` asks that the last stage be smooth and the composite projective and an isomorphism over a dense open. `IsStrongResolution` adds that the composite is an isomorphism over the smooth locus of X over k and that the preimage of its complement is the support of a simple normal crossing divisor (`Scheme.IsSncDivisor`). `Triple.IsPrincipalizedBy` requires smooth SNC centers, an SNC divisor ideal as total transform and an isomorphism off the union of ideal support and the boundary singular locus. `EmbeddedPair.IsDesingularizedBy` asks for the stagewise SNC and smooth-center conditions, avoidance of the original smooth locus by the center's intersection with the strict transform, a final smooth strict transform transverse to the boundary, and factorization of the pulled-back ideal into the strict-transform ideal times an SNC divisor ideal supported on that boundary. For Hironaka's theorems, `HasRegularIrreducibleCenters` asks every centre to be regular and irreducible, `HasSncBoundaries` asks each boundary E_i of `boundarySeq` to have only normal crossings with the centre D_i and the last one to have only normal crossings, and `HasConstantPositiveOrderAlongCenters` asks the weak transform of J to have one positive order at all points of each centre. These declarations specify conditions on sequences, not existence of such sequences.

## Watch for

- "Birational" in `IsResolution` is read as an isomorphism over a dense open, which is right for reduced X.
- `Triple.IsPrincipalizedBy` asks for an isomorphism only over X ∖ (cosupp I ∪ Sing E), not over X ∖ cosupp I as Kollár prints it [Kol07, Theorem 35].
- `CommutesWithSmoothMorphismsMeetingComponents` asserts the erase-empty clause only for smooth maps whose image meets every component of Y, less than [Wlo05, Theorem 1.0.2 (d)].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Resolution/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
