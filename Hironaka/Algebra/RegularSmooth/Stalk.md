# The `k`-algebra structure on a stalk of a scheme over `Spec k`

Module `Hironaka.Algebra.RegularSmooth.Stalk`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a morphism f : X → Spec k with k a commutative ring, `Scheme.Hom.stalkAlgebra` defines the k-algebra structure on 𝒪_{X,x} by pullback of global sections and passage to germs. It depends on f. If x ∈ U, `Scheme.Hom.germ_comp_algebraMap_sectionsAlgebra` proves that the composite k → Γ(X,U) → 𝒪_{X,x} is this same map, since restricting before taking a germ does not change it. This equality yields the scalar tower `Scheme.Hom.isScalarTower_sectionsAlgebra_stalk`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/Stalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
