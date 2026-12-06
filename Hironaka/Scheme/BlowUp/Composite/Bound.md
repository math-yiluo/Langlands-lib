# The exponent of Hironaka's `J(m)` on a chart

Module `Hironaka.Scheme.BlowUp.Composite.Bound`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an affine open `U` in a locally Noetherian scheme and a finite spanning family `s` of `I(U)`, `exists_chartIdeal_mul_pow_le` gives a bound for each chart at `c ∈ I(U)`: for every sufficiently large `m`, the chart ideal of `J′` times `(c)^m` is contained in the extension of `descendCenter I J' m` to that chart. This is the chartwise reverse inclusion needed for descent.

Write each generator as `y/c^n`. `exists_bound_of_mem_chartIdeal` clears denominators on each overlap with the charts for `s`, giving a common bound on the powers of `c/a` needed in their ideals. Multiplying the original fraction by `c^m` for `m` above the bound plus `n` produces a numerator in `I(U)^m` lying in the section ideal of the image of `J′E^m`, by the chart test (`mem_descendCenter_ideal`). A uniform bound for the finitely many generators exists by Noetherianity of the chart ring.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Composite/Bound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
