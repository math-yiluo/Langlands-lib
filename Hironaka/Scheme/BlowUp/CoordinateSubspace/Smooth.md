# Smoothness of the model blow-up

Module `Hironaka.Scheme.BlowUp.CoordinateSubspace.Smooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The file proves that the model blow-up `B_L 𝔸ⁿ_A` of affine `n`-space along the coordinate subspace of the centre ideal `centerIdeal A n r` is smooth of relative dimension `n` over `A`, together with the ring-level input this needs.

For a finite variable type `σ`, `mvPolynomialSubmersivePresentation` is the submersive presentation of `A[x_i : i ∈ σ]`, written as the quotient by the ideal spanned by the empty set, with the variables as generators and no relations; its Jacobian is the determinant of an endomorphism of the zero module, hence `1`. This gives standard smoothness of relative dimension `Nat.card σ` for that quotient, and `ringHom_isStandardSmoothOfRelativeDimension_algebraMap_mvPolynomial` transports it along the isomorphism with the polynomial ring to `algebraMap A (MvPolynomial σ A)`. The instance `mvPolynomial_isStandardSmoothOfRelativeDimension` states the same for the algebra. `isStandardSmoothOfRelativeDimension_algebraMap_of_algEquiv` transports the property along any `A`-algebra isomorphism.

On spectra, `smoothOfRelativeDimension_Spec_map_algebraMap_mvPolynomial` says `Spec A[x_0, …, x_{n-1}] → Spec A` is smooth of relative dimension `n`. The main theorem `smoothOfRelativeDimension_modelBlowUp` says the composite of the blow-up projection `affineBlowUp.π (centerIdeal A n r)` with `𝔸ⁿ_A → Spec A` is smooth of relative dimension `n`. The proof uses that this property is Zariski-local on the source and that the charts `modelChart A n r j` for `j < r` cover the blow-up; on each chart the map to `Spec A` is `Spec` of `A → A[x]`, because the chart followed by the projection is `Spec` of an `A`-algebra endomorphism of `A[x]`.

## Watch for

The relative dimension is that of the structure morphism to `Spec A`, not of the blow-up projection to `𝔸ⁿ_A`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/CoordinateSubspace/Smooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
