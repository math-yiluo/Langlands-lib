# Deleting the empty blow-ups of a pullback, and the pulled-back triple

Module `Hironaka.Scheme.BlowUpSequence.PullbackEraseEmpty`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

An empty center has unit ideal. The lemmas `strictTransform_top_left`, `markedTransform_top_left` and `weakTransform_top_left` identify the corresponding transforms with inverse image along the blow-up projection. Saturation and colon by the unit ideal are trivial; `exceptionalOrderAlong_top` uses the natural-number supremum convention that the unbounded set of admissible exponents has supremum zero.

For two divisor families, `ExtendsByEmpty` is an injective matching of indices and components, with all unmatched components equal to the unit ideal. This relation is preserved by inverse image and by the total transform of a family. It lets SNC witnesses and both kinds of order-sequence data for the enlarged family restrict to the smaller family.

Over a characteristic-zero field, with X smooth of fixed relative dimension, `IsOrderSeq.eraseEmpty` and `IsOrderGeSeq.eraseEmpty` preserve the corresponding order predicates for the same `(I, E)`. Induction transports the tail across the inverse of the empty blow-up and removes the corresponding empty exceptional component from its boundary data. The theorems `isOrderSeq_eraseEmpty_pullback_of_equidim` and `isOrderGeSeq_eraseEmpty_pullback_of_equidim` apply this after smooth pullback with an equidimensional smooth composite to the field. `isOrderSeq_eraseEmpty_pullback` and `isOrderGeSeq_eraseEmpty_pullback` instead take `h` itself smooth of fixed relative dimension. `IsOrderSeq.pullback_of_surjective` and its marked form state the pullback without deletion for a smooth surjection; their surjectivity hypothesis is not used in the proof.

For a perfect field, `Triple.pullback` constructs the triple on a scheme smooth of some fixed relative dimension over the field, with quasi-compact separated structure map and a smooth map into the old ambient scheme. Its ideal and divisor family are inverse images; `MarkedTriple.pullback` leaves the mark unchanged.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/PullbackEraseEmpty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
