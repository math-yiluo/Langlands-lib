# Derivations extend to the adic completion

Module `Hironaka.Algebra.Local.Completion`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a k-derivation D of a commutative k-algebra R and an ideal I, `Derivation.mem_pow_of_mem_pow_succ` gives D(Iⁿ⁺¹) ⊆ Iⁿ by Leibniz and induction. Thus applying D to a representative defines `Derivation.adicLevel`, from R/Iⁿ⁺¹ to R/Iⁿ. These shifted maps commute with reduction.

`Derivation.hironakaAdicCompletion` uses the input's level n+1 to define the output at level n. Compatibility with transition maps gives an element of the completion, and the derivation axioms follow by lifting representatives at level n+1 and checking each quotient. The resulting derivation agrees with D on the image of R (`Derivation.hironaka_adicCompletion_algebraMap`). No preservation of I by D is assumed; this is why the levels are shifted.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Completion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `Derivation.adicCompletion` is `Derivation.hironakaAdicCompletion` here; `Derivation.adicCompletion_val` is `Derivation.hironaka_adicCompletion_val` here; `Derivation.adicCompletion_algebraMap` is `Derivation.hironaka_adicCompletion_algebraMap` here.
- The header comment of the file says where it was copied from and what was changed.
