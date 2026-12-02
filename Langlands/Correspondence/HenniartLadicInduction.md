# Continuity of restricted and induced ℓ-adic representations

Module `Langlands.Correspondence.HenniartLadicInduction`, namespace
`Langlands.Henniart.LocalNumerical`.

`IsLadicContinuous ℓ A` (`Langlands.Correspondence.HenniartLadicClasses`) is continuity of
`A.representation : G → End(A)` for the module topology on the endomorphisms of the
finite-dimensional `ℚ̄_ℓ`-vector space `A` (`ℚ̄_ℓ = PadicAlgCl ℓ`).

## Statements

- `isLadicContinuous_restrict ℓ φ hφ hA`: for a continuous homomorphism `φ : H →* G`, the
  restriction along `φ` of an ℓ-adically continuous representation is ℓ-adically continuous.
- `isLadicContinuous_induce ℓ S hS hA`: for an open subgroup `S` of finite index of a
  topological group `G`, the induced representation `induce S A`
  (`Langlands.Weil.Representation.Induction`) of an ℓ-adically continuous representation `A`
  of `S` is ℓ-adically continuous.
- `isLadicContinuous_induceAlong ℓ ι hι hopen hcont hA`: for an injective homomorphism
  `ι : H →* G` whose range is open of finite index and whose inverse on the range
  (`Langlands.InductionAlong.rangeInverse`) is continuous, `induceAlong ι hι A` of an
  ℓ-adically continuous `A` is ℓ-adically continuous.

## Proofs

These are the arguments of `Langlands.FiniteRepresentation.isContinuous_restrict` and
`Langlands.FiniteRepresentation.isContinuous_induce`
(`Langlands.Weil.Representation.InductionContinuity`), written for the coefficient field
`ℚ̄_ℓ` in place of `ℂ`.

- Restriction: the composite of the continuous `φ` with the continuous representation.
- Induction: in the coset coordinates `Induction.coordinates S A` of the induced space, an
  element `u` of the open set `U = ⋂_q {g | q g q⁻¹ ∈ S}` (`q` running over chosen
  representatives of the right cosets, finitely many) acts block-diagonally, by
  `A(q u q⁻¹)` on the block of `q`. The block-diagonal map from tuples of endomorphisms of `A`
  is linear, hence continuous for the module topologies, and `u ↦ (A(q u q⁻¹))_q` is continuous
  on `U`. So the induced representation is continuous on the neighbourhood `U` of the
  identity, and a group homomorphism continuous at the identity is continuous.
- Induction along `ι`: by definition `induceAlong ι hι A` is the induction from the open range
  of `ι` of the restriction of `A` along the continuous inverse on the range.
