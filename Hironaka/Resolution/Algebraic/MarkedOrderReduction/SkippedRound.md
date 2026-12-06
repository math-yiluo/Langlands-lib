# The skipped round: a round of order reduction that pulls back to empty blow-ups

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.SkippedRound`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`center_pullback_eq_top_of_forall_ord_lt` treats a smooth sequence of order d over a characteristic-zero field and a smooth morphism h into the ambient. The two structure maps to the field have fixed smooth relative dimensions. If the pulled-back ideal has order below d at every point, every center of the pulled-back sequence is the unit ideal. The first center misses the source because order at its points is at least d and smooth pullback preserves order. Its empty exceptional support leaves the pulled-back weak transform below d, allowing the argument to repeat on the tail.

For an order-d assignment and a specified smooth pullback triple whose ideal has maximum order below d, `pullback_eraseEmpty_eq_nil_of_maxOrd_lt` shows that the pulled-back round becomes the empty sequence once its empty blow-ups are deleted, and that its composite (before deletion) is an isomorphism. The final weak transform is the inverse image of the pullback triple's ideal under that composite. Its final boundary consists of the pullback triple's boundary transported by the composite, with only unit ideals at additional positions. Only the order condition of the assignment is used, not its commutation with smooth morphisms.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/SkippedRound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
