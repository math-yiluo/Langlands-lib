# Functoriality of the geometric Step 3 on a marked triple under smooth surjections

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Step3Functorial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`exponentAt_step3Family_of_mem_genericPoints` identifies the exponent read from Step 3's piece family at a boundary generic point η with the natural-number order of the ideal at η. The associated face has one piece, and the sum of its exponents is the generic-point order of the monomial part.

For two marked triples of `BMOClass n m` over a characteristic-zero field and a smooth surjection h giving the specified pullback, `step3Seq_pullback_of_surjective` identifies Step 3 on the source with the pullback of Step 3 on the target. The new piece family is the refining family for h, using the enumeration of components on the source. Its exponents agree with the refining exponents because flatness maps boundary generic points to boundary generic points and smoothness preserves ideal orders. Applying the realization theorem for a smooth surjection to these equal families gives the exact sequence comparison, without erasing blow-ups.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Step3Functorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
