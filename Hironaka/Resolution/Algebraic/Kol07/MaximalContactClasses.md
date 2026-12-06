# The classes of triples in the global case of the proof of Theorem 103

Module `Hironaka.Resolution.Algebraic.Kol07.MaximalContactClasses`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a triple T = (X, I, E) over a field k, `Triple.HasDim T n` means that X → Spec k is smooth of relative dimension n. `Triple.OrderClass n m T` requires this dimension and max ord(I) ≤ m, with the bound interpreted in the extended natural numbers.

`Triple.HasMaximalContact T m` asks for an ideal H defining a smooth divisor and contained in the maximal-contact ideal Dᵐ⁻¹(I), with the exponent interpreted as natural-number subtraction. `Triple.MaximalContactClass n m T` is the intersection of `OrderClass n m` with this existence condition. These definitions impose neither a characteristic-zero hypothesis nor a separate transversality condition between E and H.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/MaximalContactClasses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
