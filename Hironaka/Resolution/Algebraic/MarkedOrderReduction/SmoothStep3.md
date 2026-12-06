# The geometric Step 3 under an arbitrary smooth morphism, up to unit members

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.SmoothStep3`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`compEquivOfIsTopErasure` identifies the component indices of an ordered divisor family with those of a subfamily obtained by deleting unit ideals. It transports a component to the same generic point with the corresponding boundary label; deleted members have empty supports. `PieceFamily.rel_ofDivisorFamily_of_isTopErasure` expresses that the same component enumeration, pieces and exponents give related piece families, with their ordered labels re-embedded along the index embedding.

For characteristic-zero marked triples in `BMOClass n m`, `step3Seq_eraseEmpty_pullback` shows that the monomial step commutes with arbitrary smooth pullback up to empty blow-ups, even if the source boundary omits unit members. The proof first uses the full pulled-back boundary, viewing its components as a refinement of the old family. The exponents agree because smooth pullback preserves orders and flatness maps boundary generic points to generic points. The realization theorem gives the erased sequence on this refinement, and the label comparison identifies it with Step 3 on the actual source boundary.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/SmoothStep3.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
