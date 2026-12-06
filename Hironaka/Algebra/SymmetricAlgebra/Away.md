# The standard charts of `Proj Sym M` and their base change

Module `Hironaka.Algebra.SymmetricAlgebra.Away`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an R-module M over a commutative ring and e = ι(x₀), `SymmetricAlgebra.dehom` maps the symmetric algebra to the degree-zero localization at e, taking a homogeneous element of degree n to a/eⁿ (`val_dehom_of_mem`). This follows by induction on the graded pieces; the homogeneous fraction representation then gives `dehom_surjective`. Given ψ : R → T, `awayLift` extends a ψ-semilinear map g : M → T into a commutative ring with g(x₀) = 1, sending ι(x)/e to g(x). The lift on the symmetric algebra factors through the ordinary localization, then restricts to its degree-zero part. Surjectivity of dehomogenization reduces uniqueness to checking constants and degree-one generators.

`SymmetricAlgebra.isPushout_away` proves base change of this chart for φ : R → S and a φ-semilinear f : M → N whose image spans N and along which every φ-semilinear map into an S-module extends S-linearly. The two base maps and the induced map of charts form a pushout of commutative rings. A cocone defines a semilinear map on M by the images of ι(x)/e; its extension to N sends f(x₀) to one and thus defines the unique chart map. This is [Sta, Tag 01N2] for the chart.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/SymmetricAlgebra/Away.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `SymmetricAlgebra.ringHom_ext` is `SymmetricAlgebra.hironaka_ringHom_ext` here.
- The header comment of the file says where it was copied from and what was changed.
