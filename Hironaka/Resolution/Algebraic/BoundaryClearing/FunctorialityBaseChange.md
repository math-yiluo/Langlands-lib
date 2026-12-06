# Functoriality of `BD_{n,m,j}` under change of fields

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.FunctorialityBaseChange`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a base-change pair of triples along a field map σ : k → L, `Hironaka.BD.ord_comap_eq_of_mem_genericPoints_baseChange` identifies the pulled-back order at a generic point of the selected boundary member with the order at its image. The flat stalk map carries the maximal ideal to the maximal ideal because the two boundary stalks are maximal ideals there. `Zminus1_baseChange` identifies the first centre with the pullback as an ideal: flatness maps generic points to generic points and lifts generizations, giving equality of supports; on that support the ideals agree with the corresponding boundary stalks, and off it both are unit ideals.

For characteristic-zero fields and D-balanced triples of exact maximum order m, `isBaseChangeOf_restrictedTriple` identifies the marked triples after the first blow-up as a base-change pair along the induced morphism `restrictedMapBaseChange` of the blown-up hypersurfaces (with `centerS_baseChange` for the restricted centre). It pastes the flat blow-up square with the restriction and field-extension squares and uses flat compatibility of the marked ideal and the boundary transforms. `domain_baseChange` transports dimension, D-balancedness (`isDBalanced_comap_of_isPullback_specMap`), exact maximum order and existence of the selected position. `rawSeq_baseChange` commutes pushforward with flat pullback and applies the base-change law of the supplied lower-dimensional assignments, which must cover dimension at most n − 1 at mark m over both fields. Finally `functor_commutesWithBaseChange` uses surjectivity of the field-extension projection to commute deletion of empty centres with pullback. See [Kol07, 34.2] and [Kol07, Lemma 102].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/FunctorialityBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
