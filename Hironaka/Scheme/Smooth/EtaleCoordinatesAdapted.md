# Étale coordinates adapted to a smooth center

Module `Hironaka.Scheme.Smooth.EtaleCoordinatesAdapted`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of relative dimension n over a perfect field and the center V(Z) smooth of relative dimension n−r with r ≤ n. At a closed point x of the center, `nonempty_etaleCoordinatesAdapted` produces an affine neighborhood with n étale coordinates in which the center is cut out by the first r coordinates. The initial list is chosen as adapted regular parameters of the stalk. Lift them to sections, shrink using the differential-basis criterion to make the coordinate morphism étale, and shrink again to spread equality of the center ideals from the stalk to the neighborhood. The conclusion gives scheme-theoretic equality of the center with the inverse image of the coordinate subspace, not just equality of supports.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/EtaleCoordinatesAdapted.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
