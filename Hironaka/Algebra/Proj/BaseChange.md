# Base change of projective space: `ℙ^{r-1}_S = Spec S ×_{Spec R} ℙ^{r-1}_R`

Module `Hironaka.Algebra.Proj.BaseChange`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For commutative rings R → S and a variable set σ, let ℙ_R = Proj R[Xᵢ : i ∈ σ] with the usual grading. The structure map is `projToSpec`, and coefficient extension induces `projMap` from ℙ_S to ℙ_R. The irrelevant ideal of the target graded ring is contained in the extension of the source irrelevant ideal, since the variables come from the source.

The cover `standardCover` consists of the opens D₊(Xⱼ). Inverse image takes each such open to the corresponding standard open on ℙ_S (`isPullback_awayι_projMap`). The ring pushout for the degree-zero localizations gives the affine pullback `isPullback_Spec_away`. Pullback is local on the target of the open cover, so `isPullback_projMap` proves that the structure maps and the two base-change maps form a cartesian square. The resulting `projBaseChangeIso` identifies ℙ_S with Spec S ×_{Spec R} ℙ_R and identifies each projection.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Proj/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
