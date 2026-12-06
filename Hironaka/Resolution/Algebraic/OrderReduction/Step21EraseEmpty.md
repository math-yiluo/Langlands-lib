# Step 2.1 of order reduction under an arbitrary smooth morphism

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step21EraseEmpty`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an exact smooth pullback of characteristic-zero triples with the appropriate dimension and maximum-order bounds, `step21Seq_eraseEmpty_pullback` proves that each prefix of Step 2.1 on the source is the pullback of the target prefix with empty blow-ups erased. This uses indifference of the boundary-clearing data to deletion of unit boundary members.

`inducedErased` is the triple on the last stage of an erased sequence carrying the full boundary transported from the unerased sequence by the last-stage isomorphism. It is the exact pullback of the unerased end triple; its actual erased counterpart drops only unit members. The embedding of the erased boundary preserves original member positions. The next boundary-clearing value on the erased triple therefore agrees with that on `inducedErased`, and smooth compatibility compares the latter with the erased pullback of the next round. The prefix comparison follows by induction and compatibility of concatenation with pullback and erasure.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step21EraseEmpty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
