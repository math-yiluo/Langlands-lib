# The standard charts of a smooth blow-up: the definitions

Module `Hironaka.Scheme.Smooth.ChartDefs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For adapted étale coordinates E on an affine open U, `EtaleCoordinatesAdapted.centerIdeal` is the ideal of Γ(X,U) spanned by the first r coordinate sections. The lemma `v_mem_centerIdeal` records membership for every qualifying index j, and `coord` packages that section as an element of the ideal. Its underlying ring element is E.v j by `coe_coord`. The bound j < r is required for this chart generator.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/ChartDefs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
