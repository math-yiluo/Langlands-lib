# The exceptional divisor of the model blow-up in a chart

Module `Hironaka.Scheme.BlowUp.CoordinateSubspace.Exceptional`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a coordinate-subspace blowup chart at `j < r`, `comap_exceptionalIdeal_modelChart` computes the exceptional ideal as `(x_j)`. The map `killPred` keeps the selected variables and kills the others. Monomial induction proves that its kernel is the ideal of the discarded variables, and renaming supplies surjectivity. `quotientCoordinateIdealAlgEquiv` identifies the quotient with the polynomial ring in the retained variables. In particular `quotientSpanXAlgEquiv` identifies the exceptional chart ring with the ring in all variables but `j`, and `smoothOfRelativeDimension_quotient_span_X` gives relative dimension `n − 1` over `A`.

`quotientCenterAlgEquiv` describes the center ring by the variables of index at least `r`. `fibreAlgEquivOverCenter` identifies the exceptional chart ring as an algebra over that center ring, with free variables indexed by `i < r`, `i ≠ j`. It checks the algebra structure on the original variables using the chart substitution; a bare algebra isomorphism over `A` would not suffice for this assertion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/CoordinateSubspace/Exceptional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
