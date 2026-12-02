# The vanishing-cycles system from its part over `Ω_s`

The module `Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction` proves
`VanishingCyclesTriangleReductionStatement` (of
`Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement`):
`VanishingCyclesMapsStatement` and `NearbyGenericFibreComparisonStatement` together imply
`VanishingCyclesTriangleStatement` (of `Langlands.Correspondence.Laumon.VanishingCycles`), in
the same universe `u`.

`VanishingCyclesMapsStatement` provides, for every strict chart, maps on the chosen vanishing
cycles (`VanishingCyclesMaps ι f`) that satisfy `IsFunctorial`, `IsEquivariant` and
`IsCoefficientCompatible`. None of these three properties involves the generic-fibre
comparisons `Φ(K) ⟶ Φ_a(K)` (the field `generic`). This module chooses these comparisons and
proves the fourth property `IsGenericCompatible` from the invertibility, Galois, specialization
and coefficient clauses of `NearbyGenericFibreComparisonStatement`. The first part of
`VanishingCyclesTriangleStatement`, the distinguished triangle and its long exact sequence, is
`chartVanishingTriangle_distinguished_exact` of
`Langlands.Correspondence.Laumon.VanishingCyclesSequence`.

Notation is that of `Langlands.Correspondence.Laumon.VanishingCycles`: `Li^* K ⟶ Ψ(K) ⟶ Φ(K)`
is the vanishing-cycles triangle `chartVanishingTriangle Λ f K` of the model formed with the
geometric generic point `Ω_s`. `Li^* K ⟶ Ψ_a(K) ⟶ Φ_a(K)` is
`algebraicChartVanishingTriangle Λ f K`, formed with the algebraic closure `Ω_a`. `T_a` is the
derived extension of scalars along a coefficient change `a : Λ ⟶ Λ'`.

## Results

`VanishingCyclesGenericFibreTriangle` provides the triangle comparison and its invertibility.
`VanishingCyclesGenericFibreMaps`, `VanishingCyclesGenericFibreAction` and
`VanishingCyclesGenericFibreCoefficients` provide the functoriality, arithmetic and coefficient
compatibilities. The reduction imports these results and assembles the system.

General facts about triangles:

- `exists_triangle_hom_of_comm`: in a pretriangulated category, a commutative square between the
  first morphisms of two distinguished triangles extends to a morphism of triangles with the
  given first two components (Mathlib's `complete_distinguished_triangle_morphism`).
- `Triangle.isIso_of_isIso₁₂`: a morphism of distinguished triangles whose first two components
  are isomorphisms is an isomorphism (Mathlib's `isIso₃_of_isIso₁₂` and
  `Triangle.isIso_of_isIsos`).
- `Triangle.exists_hom_of_isIso_conj` and its variant `Triangle.exists_hom_of_isIso_conj'`:
  for morphisms of triangles `ψ₁ : T₁ ⟶ U₁` (an isomorphism), `ψ₂ : T₂ ⟶ U₂` and
  `θ : T₁ ⟶ T₂`, and maps `a₁`, `a₂` between the first and second vertices of `U₁` and `U₂`
  with `ψ₁.hom₁ ≫ a₁ = θ.hom₁ ≫ ψ₂.hom₁` and `ψ₁.hom₂ ≫ a₂ = θ.hom₂ ≫ ψ₂.hom₂`, there is a
  morphism `θ' : U₁ ⟶ U₂` with first two components `a₁`, `a₂` and
  `ψ₁.hom₃ ≫ θ'.hom₃ = θ.hom₃ ≫ ψ₂.hom₃`. The variant takes the three third components as
  equations. The morphism is `ψ₁⁻¹ ≫ θ ≫ ψ₂`. These hold in any category with a shift.
- `comp_eq_comp_of_eq_id` and `comp_eq_comp_of_eq`: a commutative square transported along
  equations of its sides.
- `comparison_naturality_of_natTrans`: a composite `ι_D⁻¹ ≫ P ≫ Ψ_a(ι_C)` built from a natural
  transformation `P : Ψ ⋙ E_D ⟶ E_C ⋙ Ψ_a` and isomorphisms `E_C ≅ 𝟭`, `E_D ≅ 𝟭` is natural.
- `app_heq_of_heq`: components at the same object of two natural transformations agree up to
  `HEq` when the transformations do and their source and target functors are equal.

For the strict chart:

- `nearbyGenericFibreComparison_naturality`: the comparison `Ψ(K) ⟶ Ψ_a(K)`
  (`nearbyGenericFibreComparison Λ ι f K`) is natural in `K`. By definition it is the
  composite of `comparison_naturality_of_natTrans` for the pullback exchange of the morphism of models
  `algebraicGenericFibreHom ι f` (the map of geometric generic fibres over
  `Spec Ω_a ⟶ Spec Ω_s`, over identities of the total space and the special fibre), with the
  identity isomorphisms `leftDerivedUpperStarId`.
- `exists_chartVanishingTriangle_hom_algebraic Λ K hK`: when the comparison carries
  `chartSpecialization` to `algebraicChartSpecialization` (hypothesis `hK`), there is a morphism
  of triangles `chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K` with
  first component the identity and second component the comparison.
- `isIso_chartVanishingTriangle_hom_algebraic`: such a morphism of triangles is an isomorphism
  when the comparison is invertible.
- `VanishingCyclesMaps.exists_algebraicChartVanishingTriangle_map`, `_act` and `_coeff`: given
  such isomorphisms of triangles `θ` with third component `S.generic Λ K`, and the corresponding
  clause of `IsFunctorial`, `IsEquivariant` or `IsCoefficientCompatible`, the third, fourth and
  fifth clauses of `IsGenericCompatible` hold at the given data. The fourth clause also uses the
  Galois clause of `NearbyGenericFibreComparisonStatement`, the fifth its coefficient clause.
- `VanishingCyclesMaps.isGenericCompatible_isIso`, `isGenericCompatible_map`,
  `isGenericCompatible_act` and `isGenericCompatible_coeff`: the second to fifth clauses of
  `IsGenericCompatible` for a system whose generic-fibre comparisons satisfy the first clause,
  under `NearbyGenericFibreComparisonStatement`. `VanishingCyclesMaps.isGenericCompatible_of`
  combines them: a system satisfying `IsFunctorial`, `IsEquivariant`,
  `IsCoefficientCompatible` and the first clause of `IsGenericCompatible` satisfies
  `IsGenericCompatible`.
- `vanishingCyclesTriangleReduction : VanishingCyclesTriangleReductionStatement.{u}`.

## Proof

Fix a chart, and take `S` from `VanishingCyclesMapsStatement`. For each `Λ` and `K`, the
specialization clause of `NearbyGenericFibreComparisonStatement` says that
`chartSpecialization Λ f K ≫ nearbyGenericFibreComparison Λ ι f K` equals
`algebraicChartSpecialization Λ f K`. So the identity of `Li^* K` and the comparison form a
commutative square between the first morphisms of the two triangles. Both triangles are chosen
cone triangles and hence distinguished (`chosenCoconeTriangle_distinguished`), so
`exists_chartVanishingTriangle_hom_algebraic` gives a morphism of triangles `θ_{Λ,K}` over the
identity and the comparison. One such morphism is fixed by choice, and the new system `S'`
keeps the maps `map`, `act` and `coeff` of `S` and takes `S'.generic Λ K = θ_{Λ,K}.hom₃`.
Then `S'` satisfies `IsFunctorial`, `IsEquivariant` and `IsCoefficientCompatible` because `S`
does (these do not involve `generic`), and the first clause of `IsGenericCompatible` holds by
construction.

By the invertibility clause of `NearbyGenericFibreComparisonStatement` the second component of
`θ_{Λ,K}` is invertible. Its first is an identity, so `θ_{Λ,K}` is an isomorphism of triangles
(`isIso_chartVanishingTriangle_hom_algebraic`). This gives the second clause. The other three
clauses come from conjugation (`Triangle.exists_hom_of_isIso_conj'`), as the paired Markdown of
`Langlands.Correspondence.Laumon.VanishingCycles` describes. In each case the morphism of
triangles over `Ω_s` given by `S` is conjugated by `θ` on its source and target, and its
first two components are checked:

- Third clause (maps `Φ(g)`): conjugate the morphism of triangles of the first clause of
  `IsFunctorial` (over `Li^* g` and `Ψ(g)`) by `θ_{Λ,K}` and `θ_{Λ,K'}`. The first components
  agree because both comparisons are identities there. The second components agree by
  `nearbyGenericFibreComparison_naturality`. The special fibre inclusion of
  `M_a = algebraicTraitNearbyModel ι f` is by definition that of `M`, so `Li^*` is the same
  functor for both. The proof uses `exists_chosenCoconeTriangle_hom_conj`.
- Fourth clause (action): conjugate the morphism of the action clause of `IsEquivariant` at `σ`
  by `L(s_σ)^*` of `θ` and by `θ`. The first components agree because `L(s_σ)^*` preserves
  identities. The second components agree by the Galois clause of
  `NearbyGenericFibreComparisonStatement`, for the given lift `τ` of `σ`. The proof uses
  `exists_chosenCoconeTriangle_hom_mapTriangle_conj`.
- Fifth clause (coefficients): conjugate the morphism of the first clause of
  `IsCoefficientCompatible` by `T_a` of `θ_{Λ,K}` and by `θ_{Λ',T_a K}`. The second
  components agree by the coefficient clause of `NearbyGenericFibreComparisonStatement`. For the
  first components, the pullback isomorphisms `derivedUpperStarExtendScalarsIso a i` of the
  special fibre inclusions of `M_a` and `M` are equal by definition, since the two inclusions
  are. The equality of their components at `K` is obtained with `app_heq_of_heq` from the
  equality of the isomorphisms of functors. The conjugation is proved in
  `VanishingCyclesCoefficientTriangleConjugation`.

In each case the third clause of the conjugation is the required relation between the
generic-fibre comparisons and the maps of `S'`.

The proof of `isGenericCompatible_of` assembles four separate lemmas, one per clause. Their
statements repeat the clauses of `IsGenericCompatible` verbatim, so the assembly is a direct
anonymous-constructor term.

The module opens the same local instances as `Langlands.Correspondence.Laumon.VanishingCycles`
(it removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric` and gives `HasDerivedCategory.ofIsGrothendieckAbelian`
priority 20000), so that the derived categories in its statements are those of the target.
