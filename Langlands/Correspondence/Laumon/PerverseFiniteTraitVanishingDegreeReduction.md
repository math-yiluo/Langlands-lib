# Concentration of the finite-trait vanishing cycles from injectivity of specialization

The module `Langlands.Correspondence.Laumon.PerverseFiniteTraitVanishingDegreeReduction` proves
`PerverseFiniteTraitVanishingDegreeReductionStatement`
([statement](PerverseFiniteTraitSpecializationStatement.md)) as
`Langlands.Henniart.Laumon.perverseFiniteTraitVanishingDegreeReduction`. The statement says that
`PerverseFiniteTraitSpecializationInjectiveStatement` implies
`PerverseFiniteTraitVanishingDegreeStatement`. The premise says that, for a complex `F` on the
affine line with perverse Weil realization, specialization at the geometric special point `s̄`
of the trait at a finite point is injective on cohomology in degree `−1`. The conclusion says
that the stalk cohomology at `s̄` of the vanishing cycles of `F` vanishes in every degree other
than `−1`. This is the exact-sequence argument of Laumon (1987), (2.3.2), printed pp. 159–160.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

Two facts about distinguished triangles `X ⟶ Y ⟶ Z ⟶ X[1]` in the derived category of an
abelian category, read off the long exact homology sequence
(`DerivedCategory.HomologySequence`):

- `isZero_homology_obj₃_of_isZero`: if `n₀ + 1 = n₁`, `Hⁿ⁰ Y = 0` and `Hⁿ¹ X = 0`, then
  `Hⁿ⁰ Z = 0`.
- `isZero_homology_obj₃_of_mono`: if `n₀ + 1 = n₁`, `Hⁿ⁰ Y = 0` and `Hⁿ¹ X ⟶ Hⁿ¹ Y` is a
  monomorphism, then `Hⁿ⁰ Z = 0`. A monomorphism in degree `n₁` makes the connecting map
  `Hⁿ⁰ Z ⟶ Hⁿ¹ X` zero, so `Hⁿ⁰ Y ⟶ Hⁿ⁰ Z` is an epimorphism from a zero object.

The reduction:

- `perverseFiniteTraitVanishingDegreeReduction`: the proof of
  `PerverseFiniteTraitVanishingDegreeReductionStatement`.

## Proof

Fix the data `k`, `ℓ`, `κ`, `a`, `F` of the statement, with perverse Weil realization, and a
degree `n ≠ −1`. The ring `Γ(Λ[ℓ])` of global sections of the coefficients is made a field by
transporting the field structure of `PadicAlgCl ℓ` along `Profinite.PadicAlgCl.constRingHom ℓ`,
which is bijective. The ranks below are dimensions over this field.

Let `B` be the strict-chart pullback of `finiteTargetTraitComplex ℓ a F` on the identity chart of
`Spec (endRing κ)`. Let `T = pointStalkCoefficientTriangle Λ s̄ (chartVanishingTriangle Λ f B)`.
`T` is the triangle of complexes of sections at `s̄` obtained from the vanishing-cycles triangle
`Li^* B ⟶ Ψ(B) ⟶ Φ(B) ⟶`. Its first morphism is the morphism of complexes of sections that
`pointComplexMap` assigns to the stalk of `nearbySpecialization`. The triangle `T` is
distinguished by `pointStalkCoefficientTriangle_distinguished`, applied to the distinguished
chosen cocone triangle of the specialization map. The goal is the vanishing of `Hⁿ` of the third
vertex of `T`.

- First vertex. By `finiteTargetSpecialStalk`, `Hᵐ` of the first vertex is a finite module whose
  rank is the stalk dimension of `𝓗ᵐ` at the closed point of `A` under `a`. That point is a
  finite point by `fourierBaseChangePoint_mem_finitePoints`. For a perverse complex this
  dimension is zero when `m ∉ {−1, 0}` (`stalkDimension_eq_zero_of_isCurvePerverse`), so `Hᵐ` of
  the first vertex is zero.
- Second vertex. By `finiteTargetNearbyStalk`, `Hᵐ` of the second vertex is a finite module whose
  rank is that of the generic stalk of `𝓗ᵐ`. For a perverse complex, the cohomology sheaves
  `𝓗ᵐ` with `m ≠ −1` vanish on a nonempty open subset of `A`
  (`exists_open_isZero_of_isCurvePerverse`, with the closed-stalk vanishing
  `closedStalkVanishing`). Their generic stalks are then zero
  (`isZero_genericStalk_of_isZero_restrict`), so `Hᵐ` of the second vertex is zero for `m ≠ −1`.
- If `n ≠ −2`, then `n ≠ −1`, `n + 1 ≠ −1` and `n + 1 ≠ 0`, so `isZero_homology_obj₃_of_isZero`
  applies with `n₀ = n` and `n₁ = n + 1`.
- If `n = −2`, the premise gives injectivity of `H⁻¹` of the first morphism of `T`. That is a
  monomorphism of modules (`ModuleCat.mono_iff_injective`). Since `H⁻²` of the second vertex is
  zero, `isZero_homology_obj₃_of_mono` applies with `n₀ = −2` and `n₁ = −1`.

The triangle argument uses the two vanishing lemmas in `DistinguishedTriangleHomologyVanishing`.
