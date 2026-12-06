# The graph of two coordinate systems: Noetherianity and étale restrictions

Module `Hironaka.Scheme.Smooth.GraphComponent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The graph of two étale coordinate systems on an affine open is Noetherian by `isNoetherian_graph`: it is a fiber product of affine schemes and is locally of finite type over the Noetherian affine space through the étale maps. Its affineness supplies quasi-compactness. The instance `etale_ι_comp` retains étaleness when the source is restricted to an open, and `NbhdPair.toEtaleNbhdPair_ψ` identifies the two maps to X with the old maps followed by the affine open inclusion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/GraphComponent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
