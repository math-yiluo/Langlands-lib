# The realised Step 3 under a change of fields

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.BaseChangeRealize`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a field-change square of triples with projection p, `exists_refinesAlong_baseChange` constructs a refining piece family on the source realizing the pulled-back boundary. Flatness identifies a parent of each new irreducible component; each child inherits its parent's label and exponent. `refines_toState_of_isBaseChangeOf` uses surjectivity of p to refine the entire original combinatorial state rather than just the nerve visible over the image.

With characteristic-zero ground field, valid piece families, the indicated refinement and realization of the pulled-back boundary, and dimension bounds on both triples, `realize_pullback_of_isBaseChangeOf` identifies the new monomial sequence with the pullback of the old one. The proof compares the combinatorial runs by `step3_chain` and realizes the resulting chain using flatness and surjectivity, with smooth structure maps over the respective fields. No empty step is deleted.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/BaseChangeRealize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
