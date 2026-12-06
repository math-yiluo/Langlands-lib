# The exceptional divisor is locally `(Z ∩ U) ×_k ℙ^{r-1}_k`

Module `Hironaka.Scheme.Smooth.ExceptionalBundle`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For the coordinate center of codimension r in affine n-space with r ≤ n, `coordinateSubspaceIsoSpec` identifies the center with the spectrum of the quotient polynomial ring. The theorem `exists_iso_exceptional_coordinateSubspace_proj` identifies the exceptional subscheme over the center with Proj of a polynomial ring over that quotient in r variables with their usual grading. With the base change of projective space, `isPullback_exceptional_coordinateSubspace_proj` makes the map from the exceptional divisor to the coordinate center L the base change of ℙ^{r−1}_k → Spec k along L → Spec k.

For a chart of étale coordinates adapted to Z on an affine open U (no smoothness assumed), `exists_isPullback_exceptional_proj` makes F_U → Z ∩ U, for the exceptional divisor F_U of the blow-up of U along Z ∩ U, the base change of ℙ^{r−1}_k → Spec k along Z ∩ U → Spec k, and `exists_iso_exceptional_pullback_proj` gives the resulting isomorphism F_U ≅ (Z ∩ U) ×_k ℙ^{r−1}_k over Z ∩ U. The proof pastes the chart square of the exceptional divisor over the coordinate model onto the model square. For any open U of X, `isPullback_restrictHom` makes the blow-up of U along Z ∩ U the base change of the blow-up of X along U → X, and `isPullback_exceptionalRestrictPiece_subschemeMap` gives F_U = F ×_Z (Z ∩ U).

For a perfect field with ambient and center smooth of relative dimensions n and n−r, `exists_iso_fiber_proj` identifies every fiber of the exceptional divisor over a point z of the center with Proj of the r-variable polynomial algebra over κ(z), compatibly with the map to Spec κ(z). An adapted chart covers the point, and the description of the model fiber commutes with the residue-field identifications of the open restriction. For positive r this is projective space of dimension r−1; the result uses the Proj model also for r = 0.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/ExceptionalBundle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
