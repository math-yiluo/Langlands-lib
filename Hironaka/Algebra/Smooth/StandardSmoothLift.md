# The standard-smooth lift of a presentation along a closed embedding

Module `Hironaka.Algebra.Smooth.StandardSmoothLift`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Given a surjective algebra map R' → R and a submersive presentation P of an R-algebra S, `liftRelation` lifts each relation coefficientwise to a polynomial over R'. The quotient T by these lifts is `LiftedQuot`. Reducing coefficients to R recovers the original relation ideal, so `baseChangeEquiv` identifies R ⊗_{R'} T with S.

Let Δ be the determinant of the selected Jacobian minor in the lifted presentation. In T[1/Δ] the presentation is submersive: introducing w and the relation wΔ − 1 multiplies the original Jacobian by a second factor of Δ, so the determinant is a unit. With finitely many variables and relations, `isStandardSmoothOfRelativeDimension_ambient` gives standard smoothness over R' of relative dimension `P.dimension`; the extra variable and equation cancel in that count.

With a compatible R'-algebra structure on S, `isPushout_liftedQuot` expresses the tensor equivalence as a ring pushout. The map T → S is surjective because each pure tensor is representable by 1 ⊗ t using the base surjection. The lifted determinant maps to the unit Jacobian of P, so `ambientToS_surjective` extends that surjection to T[1/Δ] → S.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Smooth/StandardSmoothLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
