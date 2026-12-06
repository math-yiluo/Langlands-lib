# Renumbering components and labels

Module `Hironaka.Resolution.Algebraic.Monomial.Restrict.Rename`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MonomialState.Rel ρ σ D P` encodes renumberings of the live component indices and labels of D into P, strictly increasing on those ranges. The bound and mark agree, exponent values are preserved on corresponding components, labels are mapped by σ, and the nerve of P is the image of the nerve of D. P may have further components outside every face and unused labels. `Rel.refl` uses identity maps.

`sortedList_image` and the lexicographic comparison lemmas show that increasing label renumbering preserves the ordering of sorted label tuples. Component renumbering preserves face cardinalities and exponent totals. With the nerve image equality these facts give correspondence for the size-r faces and `Star`, and `Rel.choice_eq` shows that the phase choice on P consists exactly of the images of the choices on D, including equality of emptiness.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Restrict/Rename.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
