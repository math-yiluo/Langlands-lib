# Base change of the projective bundle of a module

Module `Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The affine open cover `chartCover` of P(M) consists of the Proj charts of the degree-one elements ι(x) for x in M, which generate the irrelevant ideal. On each chart, `awayι_π` expresses the structure morphism as the spectrum of the map from R into the degree-zero localization. For a semilinear map f : M → N over φ : R → S with S-spanning image, `isPullback_awayι_map` identifies the inverse image of the chart of ι(x) with the chart of ι(f(x)).

If every φ-semilinear map from M to an S-module extends along f to an S-linear map from N, `isPullback_map` gives the cartesian base-change square for P(N) → P(M) over Spec S → Spec R. The proof takes spectra of the pushout of the degree-zero chart rings and checks the square on the chart cover. The extension premise is additional to spanning; spanning alone is used to define the projective-bundle map. The lemma `isPullback_mapHom` uses a morphism of bundled rings.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ProjectiveBundle/Affine/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
