# The class of marked triples along a smooth blow-up sequence

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.InducedClass`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MarkedTriple.bmoClass_induced` shows that every stage of a smooth blow-up sequence of order at least the mark for a characteristic-zero marked triple in `BMOClass n m` again belongs to that class. The induced triple retains the mark, and the sequence preserves the original smooth relative dimension, which was bounded by n. The order condition supplies the smoothness of the sequence and the induced data.

`bmoClass_of_boClass` gives another way to enter the marked class: mark a triple of `BOClass n m` at m. Positivity and the dimension bound are inherited, and mark equality holds by definition.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/InducedClass.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
