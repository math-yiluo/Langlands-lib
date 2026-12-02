# Relative tori over `𝒪[F]` split over the integers of a finite unramified extension

Module `Langlands.GroupScheme.IntegralModel.UnramifiedTorusFiniteSplitting`, namespace
`Langlands.GroupScheme.IntegralModel.UnramifiedTorusSplitting`.

Throughout, `F` is a nonarchimedean local field with the normed-field structure `localNormedField F`
(local instances), and for an algebraic extension `L/F` the ring `extensionIntegers F L` is the
valuation subring of the spectral valuation of `L`.

## Declarations

- `spectralValuation_hasExtension F L`: for an algebraic extension `L/F`, the spectral valuation
  of `L` extends the canonical valuation of `F` (`Valuation.HasExtension`). The proof uses
  `spectralNorm_extends` and `localNormedField_le`. The module uses it, through
  `Valuation.HasExtension.instAlgebraInteger`, to make `extensionIntegers F L` an
  `𝒪[F]`-algebra (local instance); the same construction appears in
  `Langlands.GroupScheme.IntegralModel.SpectralIntegralPointAction`.
- `integerCoefficientsAlgHom F E hE`: for an intermediate field `E` of the separable closure with
  `E ≤ inertiaFixedField F`, the ring isomorphism
  `Descent.FiniteUnramified.integerCoefficientsEquiv F E hE` from the coefficient subring of the
  maximal unramified integers onto the spectral integers of `E`, read as an `𝒪[F]`-algebra map.
- `exists_finiteUnramified_isSplitTorus F T hT`: let `T` be a commutative group scheme over
  `𝒪[F]` which is a relative torus (`RelativeTorus.IsTorus T.toGrp`). Then there is an
  intermediate field `E` of `SeparableClosure F`, finite-dimensional and Galois over `F`,
  contained in `inertiaFixedField F` and arithmetically unramified (`ArithmeticUnramified F E`),
  such that the base change of `T` to `extensionIntegers F E` is a split torus.

## Proof of the splitting theorem

The maximal unramified integers `fixedFieldIntegers F` are Henselian with algebraically closed
residue field (`fixedFieldIntegersIsHenselian`, `fixedFieldResidueIsAlgClosure`), so
`RelativeTorus.IsTorus.isSplitTorus_of_henselian` splits `T` over them: an isomorphism with a
standard split torus `splitTorus _ I`. A relative torus is smooth and affine, so
`Descent.FiniteCoefficient.isomorphismModel` descends this isomorphism to a finitely generated
`𝒪[F]`-subalgebra of `fixedFieldIntegers F`. By
`Descent.FiniteUnramified.exists_integerCoefficients`, that subalgebra lies in the coefficient
subring of a finite Galois arithmetically unramified field `E ≤ inertiaFixedField F`. Base change
along the composite `𝒪[F]`-algebra map to `extensionIntegers F E` (through
`integerCoefficientsAlgHom`), together with `Descent.pullbackComparison` and
`IsSplitTorus.baseChange`, gives the splitting over `extensionIntegers F E`.

This is a derived assembly of Library results; it adds no axiom.
