# Étale coordinates: the coordinate morphism `U ⟶ 𝔸ⁿ_k`

Module `Hironaka.Scheme.Smooth.EtaleCoordinates`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On an affine open U, `etale_toAffineSpace_iff` translates étaleness of the morphism given by n sections into étaleness of the ring evaluation map from the polynomial algebra. The identity `homOfLE_toAffineSpace` identifies restriction of that morphism with evaluation at the restricted sections; étaleness persists on smaller opens.

For a nonzero standard smooth k-algebra of relative dimension n, `etale_aeval_of_isStandardSmoothOfRelativeDimension` makes evaluation at n elements étale if their differentials span the module of relative differentials. The proof applies the differential criterion for a smooth algebra of the same relative dimension as the polynomial algebra.

For f smooth of fixed relative dimension n, `exists_etale_toAffineSpace_of_basis` starts from n sections on an affine neighborhood whose differentials form a basis after passing to the residue-field fiber at x. On a standard smooth affine neighborhood inside the given open, Nakayama gives spanning at the stalk and clearing denominators gives spanning on a basic open containing x. Standard smoothness of relative dimension n persists on basic opens (`isStandardSmoothOfRelativeDimension_basicOpen`), so the result is an affine open U with x ∈ U ⊆ V on which the restricted sections give an étale morphism U → 𝔸ⁿ_k. The point need not be closed if the differential-basis hypothesis is met.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/EtaleCoordinates.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.mem_basicOpen_iff_notMem_primeIdealOf` is `AlgebraicGeometry.hironaka_mem_basicOpen_iff_notMem_primeIdealOf` here.
- The header comment of the file says where it was copied from and what was changed.
