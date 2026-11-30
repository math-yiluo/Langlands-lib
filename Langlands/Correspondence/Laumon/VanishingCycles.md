# Vanishing cycles on the strict charts

This module defines the vanishing cycles `Φ` of the strict charts as the cofiber of
specialization and states their properties. Its two rows in §4.4 of
`notes/henniart/laumon-local-fourier-weil-conjectures-design.md` are `VanishingCycles`.

- The first row's definition is `vanishingCycles`. Its statements are
  `VanishingCyclesTriangleStatement`, `VanishingCyclesProperExchangeStatement` and
  `VanishingCyclesTraitChangeStatement`, the names of the design note. The proper exchange has
  two further statements, by coefficients: `VanishingCyclesFiniteProperExchangeStatement` for
  finite coefficient rings, and `VanishingCyclesAdicProperExchangeStatement` for the integral
  and rational `ℓ`-adic coefficients. The pointed local restriction of the row is the second
  conjunct of `VanishingCyclesProperExchangeStatement`.
- The second row's statement is `StrictIdentityTraitCyclesStatement`.

The other definitions of the module are `chosenCoconeTriangle`, `chartVanishingTriangle`,
`chartVanishingCycles`, `algebraicChartVanishingTriangle`, `algebraicChartVanishingCycles`,
`specialFibreAction`, `strictLocalSpecialization`, `strictLocalStalkIso`, `selfNearbyModel`,
`selfModelSpecialization` and `specialFibreUnitIso`, the property `IsVanishingCyclesAction`, the
structure `VanishingCyclesMaps` and its properties `VanishingCyclesMaps.IsFunctorial`,
`IsEquivariant`, `IsCoefficientCompatible`, `IsGenericCompatible` and `IsSystem`, and the
properties `IsVanishingCyclesProperExchange` and `IsProperExchangeCoefficientCompatible` of
morphisms between the triangles of two charts. The module
also has the lemma `chosenCoconeTriangle_distinguished` and the instance
`commShift_leftDerivedExtendScalars_coefficientMap`.

## Notation

The strict chart `X^nr` of a chart `f : X ⟶ Spec A` with base map `ι`, its special fibre
`X^nr_s̄`, the projection `p : X^nr ⟶ X`, the model `M = traitNearbyModel ι f` with
`Ψ = Li^* Rj_* Lε^*` and the pullback `B^nr` of a complex `B` on `X` are those of the module
`Langlands.Correspondence.Laumon.NearbyCycles`. For a complex `K` on `X^nr`,
`chartSpecialization Λ f K : Li^* K ⟶ Ψ(K)` is the specialization map of the module
`Langlands.Correspondence.Laumon.NearbySpecialization`, and
`nearbySpecialization Λ f B` is its value at `B^nr`. The model `M_a` with geometric generic field
`Ω_a`, its specialization `algebraicChartSpecialization`, the generic-fibre comparison
`nearbyGenericFibreComparison : Ψ ⟶ Ψ_a` and the action `algebraicNearbyCyclesAction` on `Ψ_a`
are those of the module `Langlands.Correspondence.Laumon.NearbyGenericFibre`.

For a coefficient change `a : Λ ⟶ Λ'`, `T_a` is the derived extension of scalars
`L(Mod.extendScalars (coefficientMap a Y))` on a scheme `Y`. For a morphism `h` of schemes,
`P_h : T_a Lh^* ≅ Lh^* T_a` is weil-conjectures' `derivedUpperStarExtendScalarsIso a h`, and
`ρ_h : T_a Rh_* ⟶ Rh_* T_a` is `derivedUpperStarExtendScalarsPushHom a h`, the mate of the
inverse of `P_h`. The coefficient comparison `T_a Ψ(K) ⟶ Ψ(T_a K)` of nearby cycles is the
Library `chartNearbyCyclesCoefficientMap f a K`.

## How `Φ` is formed

In SGA 7 XIII, (1.4.2), p. 97, the vanishing cycles are formed by a cone construction on
complexes, which is functorial. The derived categories of weil-conjectures and of Mathlib are
triangulated categories, and a cone is unique only up to a non-unique isomorphism. Neither
library provides a functorial cone or a model category for these derived categories. So the
module forms `Φ` by a choice.

- `chosenCoconeTriangle u` is, for a morphism `u : X ⟶ Y` of a pretriangulated category, a
  distinguished triangle `X ⟶ Y ⟶ Z ⟶ X[1]` with first morphism `u`. It is chosen by
  `Classical.choose` from the existence axiom of pretriangulated categories, Mathlib's
  `Pretriangulated.distinguished_cocone_triangle`. The lemma
  `chosenCoconeTriangle_distinguished` says that it is distinguished.
- `chartVanishingTriangle Λ f K` is the chosen triangle on `chartSpecialization Λ f K`, that is,
  `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]`. `chartVanishingCycles Λ f K` is its third vertex `Φ(K)`.
- `vanishingCycles Λ f B` is `Φ(B^nr)`, the vanishing cycles of an arithmetic input `B` on `X`.
- `algebraicChartVanishingTriangle Λ f K` is the chosen triangle on
  `algebraicChartSpecialization Λ f K`, and `algebraicChartVanishingCycles Λ f K` is its third
  vertex `Φ_a(K)`, the vanishing cycles of `M_a`.

The maps on `Φ` are therefore not part of the definition. The module handles them in two ways.

- On one chart, the maps that the functorial cone of SGA 7 carries are collected in the
  structure `VanishingCyclesMaps`: the maps of `Φ` on morphisms of complexes, the arithmetic
  action, the coefficient comparisons and the generic-fibre comparisons. The property
  `VanishingCyclesMaps.IsSystem` states their compatibility with the triangles and with each
  other. `VanishingCyclesTriangleStatement` asserts that such a system exists. One system
  serves all coefficient rings and all complexes of the chart, so its maps are related to each
  other, which separately chosen maps would not be.
- Between two charts or two traits (proper exchange, pointed local restriction, change of
  trait), each statement asserts that a morphism of triangles exists with the given maps on
  `Li^*` and on `Ψ`. Such a morphism exists by the axioms of a triangulated category once the
  square of the first two components commutes (Mathlib's
  `Pretriangulated.complete_distinguished_triangle_morphism`). Its third component is
  invertible once the first two are, by Mathlib's `Pretriangulated.isIso₃_of_isIso₁₂`.

## Further definitions

- `specialFibreAction Λ f B σ hσ : L(s_σ)^* Li^* B^nr ⟶ Li^* B^nr`, for `σ` preserving `ι` and
  `s_σ = strictChartSpecialGalois f σ hσ`, is the action on the first vertex. It is the pullback
  comparison of the special-fibre square of `traitNearbyModelGalois f σ hσ`, followed by the
  identification of the pullback of `B^nr` along `strictChartGalois f σ hσ` with `B^nr`. The
  fourth conjunct of the Library statement `NearbySpecializationNaturalityStatement` says that
  `nearbySpecialization` intertwines it with `nearbyCyclesAction`.
- `IsVanishingCyclesAction Λ f B φ` is a property of a family `φ` of maps
  `φ_σ : L(s_σ)^* Φ(B) ⟶ Φ(B)`, for the `σ` preserving `ι`. It has three parts. For each `σ`,
  some morphism from the pullback of the triangle along `s_σ` to the triangle has components
  `specialFibreAction`, `nearbyCyclesAction` and `φ_σ`. The unit law holds: `φ_1` is the
  identification `L(𝟙)^* ≅ 𝟭`. The composition law holds: `φ_{σσ'}` is the pullback comparison
  followed by `L(s_σ)^* φ_{σ'}` and `φ_σ`. These are the laws of the Library statement
  `NearbyStalkGaloisStatement` for `nearbyCyclesAction`. The property specifies the action on
  `Φ(B)` whose stalks carry the Galois representations of Laumon (2.4.2.1), p. 162.
- `strictLocalSpecialization Λ f x B`, for a geometric point `x : Spec F ⟶ X^nr_s̄` with `F`
  separably closed, is specialization on the strict localization `X^nr_(x)` of `X^nr` at `x`.
  Write `p_x : X^nr_(x) ⟶ X^nr` for its map to `X^nr`, `a` for the inclusion of its generic
  fibre `X^nr_(x) ×_{X^nr} (X^nr)_η̄` and `s` for its closed point. The map is the stalk at `s` of
  the unit `Lp_x^* B^nr ⟶ Ra_* La^* Lp_x^* B^nr`. Its target is the Library germ
  `strictLocalNearbyGerm Λ x B`.
- `strictLocalStalkIso Λ f x K : Lx^* Li^* K ≅ Ls^* Lp_x^* K` is the identification of the two
  stalks given by `s ≫ p_x = x ≫ i`.
- `selfNearbyModel j i` is the model with total space and source `Z`, geometric generic fibre
  `G`, special fibre `Z'` and `ε = j`, for `j : G ⟶ Z` and `i : Z' ⟶ Z`.
  `selfModelSpecialization Λ j i K : Li^* K ⟶ Ψ(K)` is its specialization map, defined as
  `chartSpecialization` is.
- `specialFibreUnitIso Λ f : Li^* Lp^* Λ ≅ Λ` is the composite of the unit isomorphisms
  `leftDerivedUpperStarUnitIso` of the pullbacks along `p` and `i`.
- The instance `commShift_leftDerivedExtendScalars_coefficientMap` is weil-conjectures'
  `Mod.commShift_leftDerivedExtendScalars` for `coefficientMap a Y`. It is given with the
  symmetric structure `proEtSheafSymmetricCategory Y` of the module
  `Langlands.Correspondence.Laumon.NearbyCycleCoefficients`, for which instance search finds the
  commutativity of the coefficient rings. With it, `T_a` acts on triangles.

## The system of maps on `Φ`

`VanishingCyclesMaps ι f` is a structure of four families of maps on the chosen vanishing
cycles of the chart, each for all coefficient rings.

- `map Λ g : Φ(K) ⟶ Φ(K')` for a morphism `g : K ⟶ K'` of complexes on `X^nr`.
- `act Λ B σ hσ : L(s_σ)^* Φ(B) ⟶ Φ(B)` for a complex `B` on `X` and `σ` preserving `ι`.
- `coeff a K : T_a Φ(K) ⟶ Φ(T_a K)` for a coefficient change `a : Λ ⟶ Λ'` and `K` on `X^nr`.
- `generic Λ K : Φ(K) ⟶ Φ_a(K)` for `K` on `X^nr`.

The structure holds the maps only. For `S : VanishingCyclesMaps ι f`, four properties state
their compatibility, and `S.IsSystem` is their conjunction.

`S.IsFunctorial` has three parts. `S.map Λ g` is the third component of a morphism from the
triangle of `K` to the triangle of `K'` whose first two components are `Li^* g` and `Ψ(g)`.
`S.map` preserves identities. `S.map` preserves composition.

`S.IsEquivariant` has two parts. For every `B`, the family `S.act Λ B` satisfies
`IsVanishingCyclesAction`. The action is natural in `B`: for `g : B ⟶ B'`, with
`g^nr = Lp^* g`, one has `L(s_σ)^* Φ(g^nr) ≫ act_{B'} = act_B ≫ Φ(g^nr)`.

`S.IsCoefficientCompatible` has five parts, for coefficient changes `a : Λ ⟶ Λ'`.

1. `S.coeff a K` is the third component of a morphism from `T_a` of the triangle of `K` to the
   triangle of `T_a K`, whose first component is the pullback isomorphism `P_i` at `K` and whose
   second is `chartNearbyCyclesCoefficientMap f a K`.
2. `S.coeff a K` is invertible when `chartNearbyCyclesCoefficientMap f a K` is.
3. It is natural in `K`: `T_a Φ(g) ≫ coeff_{K'} = coeff_K ≫ Φ(T_a g)`.
4. It intertwines the actions. For `B` on `X`, write `c_B : T_a Φ(B) ⟶ Φ(T_a B)` for
   `S.coeff a B^nr` followed by `Φ` of the identification `T_a Lp^* B ≅ Lp^* T_a B`. Then
   `T_a(act_B) ≫ c_B = P_{s_σ} ≫ L(s_σ)^* c_B ≫ act_{T_a B}`. This is the form of the third
   conjunct of the Library statement `NearbyCyclesCoefficientNaturalityStatement` for `Ψ`.
5. It is transitive. For `a ≫ b = c`, the comparison for `c` followed by `Φ` of the transitivity
   isomorphism `T_c ≅ T_b T_a` (`coefficientChangeCompIso`) is that isomorphism on `Φ(K)`
   followed by `T_b(coeff_a)` and `coeff_b`. This is the form of the fourth conjunct of the same
   Library statement.

`S.IsGenericCompatible` has five parts.

1. `S.generic Λ K` is the third component of a morphism from the triangle of `K` to the
   triangle of `M_a` at `K`, whose first component is the identity and whose second is
   `nearbyGenericFibreComparison Λ ι f K`.
2. `S.generic Λ K` is invertible.
3. For `g : K ⟶ K'`, some morphism `θ` from the triangle of `M_a` at `K` to that at `K'` has
   first two components `Li^* g` and `Ψ_a(g)`, and `Φ(g) ≫ generic_{K'} = generic_K ≫ θ₃`.
4. For `B` on `X`, `σ` preserving `ι` and a lift `τ` of `σ` to `Ω_a`, some morphism `θ` from the
   pullback along `s_σ` of the triangle of `M_a` at `B^nr` to that triangle has first two
   components `specialFibreAction` and `algebraicNearbyCyclesAction Λ f B σ hσ τ hτ`, and
   `L(s_σ)^* generic ≫ θ₃ = act_B ≫ generic`.
5. For `a : Λ ⟶ Λ'`, some morphism `θ` from `T_a` of the triangle of `M_a` at `K` to the triangle
   of `M_a` at `T_a K` has first component `P_i` at `K` and second component
   `(algebraicTraitNearbyModel ι f).extendScalarsComparison a K`, and
   `T_a(generic_K) ≫ θ₃ = coeff_K ≫ generic_{T_a K}`.

Parts 3 to 5 transport the maps of `S` to the chosen cones `Φ_a` of `M_a`, on which no maps are
chosen. They follow from parts 1 and 2 with the corresponding parts of the other properties:
`θ` is the conjugate by the isomorphism of triangles of part 1. Its second component is the
stated one by the naturality of `nearbyGenericFibreComparison` and by the action and
coefficient conjuncts of the Library statement `NearbyGenericFibreComparisonStatement`.

## Proper exchanges of triangles

Take two charts, a morphism of models `φ : traitNearbyModel ι₁ f₁ ⟶ traitNearbyModel ι₂ f₂` over
`a : X₁^nr ⟶ X₂^nr` and `a' : X₁^nr_s̄ ⟶ X₂^nr_s̄`, and the special-fibre square `sq`. Write `Φ₁`
and `Φ₂` for the vanishing cycles of the two charts.

- `IsVanishingCyclesProperExchange Λ φ sq K θ` is a property of a morphism `θ` from the triangle
  of `Ra_* K` on the second chart to `Ra'_*` of the triangle of `K` on the first. It says that
  the first component of `θ` is the base change map `β : Li₂^* Ra_* K ⟶ Ra'_* Li₁^* K`, the mate
  of the pullback comparison of `sq`, and that the second is the pushforward exchange
  `χ = φ.pushforwardExchange : Ψ₂(Ra_* K) ⟶ Ra'_* Ψ₁(K)`. The third component
  `θ₃ : Φ₂(Ra_* K) ⟶ Ra'_* Φ₁(K)` is not prescribed.
- `IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K t t'` relates a map
  `t : Φ₂(Ra_* K) ⟶ Ra'_* Φ₁(K)` with coefficients `Λ` and a map
  `t' : Φ₂(Ra_* T_α K) ⟶ Ra'_* Φ₁(T_α K)` with coefficients `Λ'`, for a coefficient change
  `α : Λ ⟶ Λ'` and maps `S₁`, `S₂` on the vanishing cycles of the two charts. Write `ρ_h` for
  the comparison `T_α Rh_* ⟶ Rh_* T_α` (`derivedUpperStarExtendScalarsPushHom α h`). The
  property is the equation

  `T_α(t) ≫ ρ_{a'} ≫ Ra'_*(S₁.coeff α K) = S₂.coeff α (Ra_* K) ≫ Φ₂(ρ_a) ≫ t'`

  of maps `T_α Φ₂(Ra_* K) ⟶ Ra'_* Φ₁(T_α K)`. Here `ρ_{a'}` is taken at `Φ₁(K)`, `ρ_a` at `K`,
  and `Φ₂(ρ_a)` is `S₂.map Λ' (ρ_a)`. On the left, the map `T_α Ra'_* Φ₁(K) ⟶ Ra'_* Φ₁(T_α K)`
  is the comparison of the target `Ra'_* Φ₁`. On the right, the map
  `T_α Φ₂(Ra_* K) ⟶ Φ₂(Ra_* T_α K)` is the comparison of the source `Φ₂ Ra_*`. So the equation
  says that `t` and `t'` correspond under the coefficient comparisons of the two sides.

## Statements

`VanishingCyclesTriangleStatement` has two parts, for every chart.

1. The triangle and its long exact sequence. For every `Λ` and every `K` on `X^nr`,
   `chartVanishingTriangle` is distinguished. With `H = DerivedCategory.homologyFunctor _ 0` and
   its shifts `Hⁿ`, the sequence
   `Hⁿ(Li^* K) ⟶ Hⁿ(Ψ K) ⟶ Hⁿ(Φ K) ⟶ Hⁿ⁺¹(Li^* K) ⟶ Hⁿ⁺¹(Ψ K)` is exact, with the connecting map
   `homologySequenceδ`. This is the triangle (1.4.2.2) of SGA 7 XIII, pp. 97–98, and the
   definition of `RΦ` in 2.1.1, pp. 98–99. There they are formed for bounded below étale
   complexes with torsion prime to the residue characteristic. The triangle here is formed for
   every condensed coefficient ring and every complex.
2. The system. There is `S : VanishingCyclesMaps ι f` with `S.IsSystem`. So the chosen `Φ` is
   functorial in the complex, compatibly with the triangle. `Φ(B)` of an arithmetic input
   carries an action of the Galois group of the target, compatible with the triangle and
   natural in `B`; Laumon (2.4.2.1), p. 162, uses this action on `RΦ`. The coefficient
   comparisons are natural, equivariant and transitive, and so are the generic-fibre
   comparisons, which are invertible.

Part 2 contains the compatibility of `Φ` with reduction and rationalization. Let `L` be a finite
subextension of `ℚ̄_ℓ` over `ℚ_ℓ`, with integers `𝒪_L` and residue field `𝔽_L`. For the
reductions `𝒪_L ⟶ 𝒪_L ⧸ (ℓⁿ)` and `𝒪_L ⟶ 𝔽_L` and for the scalar extensions `𝒪_L ⟶ L ⟶ ℚ̄_ℓ`,
the Library statements `NearbyCyclesReductionStatement` and
`NearbyCyclesRationalizationStatement` give the invertibility of the coefficient comparison of
`Ψ(B)` for the inputs `B` they cover. That comparison is `chartNearbyCyclesCoefficientMap` at
`B^nr` followed by `Ψ` of an isomorphism. So by part 2 of `IsCoefficientCompatible` the
comparison `S.coeff a B^nr` of `Φ` is invertible for the same inputs, and by part 4 it is
equivariant.

`VanishingCyclesProperExchangeStatement` has four parts, for every `Λ`.

1. Proper exchange on charts over the same strict target. Take a morphism of models
   `φ : traitNearbyModel ι₁ f₁ ⟶ traitNearbyModel ι₂ f₂` over `a : X₁^nr ⟶ X₂^nr` and
   `a' : X₁^nr_s̄ ⟶ X₂^nr_s̄`, with `φ.total = a` and `sq` the special-fibre square. For every
   `K` on `X₁^nr`, some morphism from the triangle of `Ra_* K` to `Ra'_*` of the triangle of `K`
   has the two prescribed components of `IsVanishingCyclesProperExchange`: the base change map
   `β` and the pushforward exchange `χ`. Its third component is invertible when the first two
   are. SGA 7 XIII (2.1.7.1), p. 101, is the
   comparison `RΨ Rf_* ⟶ Rf_* RΨ` of nearby cycles, invertible for proper `f`. The comparison of
   `RΦ` stated here is derived from it and the base change map through the triangle. The square
   of the first two components is the pushforward conjunct of
   `NearbySpecializationNaturalityStatement`.
2. Pointed local restriction. For every `B` on `X` and every geometric point `x` of `X^nr_s̄`
   with separably closed field, some morphism from the stalk at `x` of the triangle of `B^nr` to
   the chosen triangle on `strictLocalSpecialization` has two prescribed components. The first
   is `strictLocalStalkIso`. The second is the Library restriction
   `strictNearbyStalkRestriction Λ x B`. Its third component is invertible when the restriction
   is. The Library statement `StrictNearbyStalkFormulaStatement` asserts that the restriction
   is invertible when `k` is finite, the coefficient ring is a finite discrete ring `T` in
   which the characteristic of `k` is invertible, and `B` is bounded below of étale origin.
   Under these conditions the stalk of `Φ` at `x` is the cone of specialization on the strict
   localization, as in SGA 7 XIII, (2.1.2.3) and Proposition (2.1.4), pp. 99–100.
3. Coefficients, the two prescribed components. Take a coefficient change `α : Λ ⟶ Λ'` and the
   data of part 1. The two prescribed components commute with `α`, through `ρ` and the
   coefficient comparisons:
   - `T_α(β_Λ) ≫ ρ_{a'} ≫ Ra'_*(P_{i₁}) = P_{i₂} ≫ Li₂^*(ρ_a) ≫ β_{Λ'}`, as maps
     `T_α Li₂^* Ra_* K ⟶ Ra'_* Li₁^* T_α K`;
   - `T_α(χ_Λ) ≫ ρ_{a'} ≫ Ra'_*(c₁) = c₂ ≫ Ψ₂(ρ_a) ≫ χ_{Λ'}`, as maps
     `T_α Ψ₂(Ra_* K) ⟶ Ra'_* Ψ₁(T_α K)`, where `c₁` and `c₂` are
     `chartNearbyCyclesCoefficientMap` of the two charts.

   So the maps `β` and `χ` with coefficients `Λ'` at `T_α K` are identified with `T_α` of the
   maps `β` and `χ` with coefficients `Λ` at `K`, wherever `ρ_a`, `ρ_{a'}` and the coefficient
   comparisons of `Li^*` and `Ψ` are invertible. The two identities are mates of cube identities
   for the pullbacks: weil-conjectures' `derivedUpperStarExtendScalarsIso_cube` for the square
   `sq`, and `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app` for the pullback
   exchange of `φ`, of which `χ` is the mate. The passage to mates is
   `CategoryTheory.mateEquiv_app_cube`. These identities say nothing about the third component
   of a proper exchange of triangles. That component is not determined by `β` and `χ`: when the
   specialization map is zero, the cone is a direct sum, and it has automorphisms that induce
   the identity on both other vertices and are not the identity. Part 4 is the statement about
   the third component.
4. Coefficients, the third component. Take a coefficient change `α : Λ ⟶ Λ'`, the data of part
   1, and maps `S₁` and `S₂` on the vanishing cycles of the two charts with `S₁.IsSystem` and
   `S₂.IsSystem`. Let `K` be a complex on `X₁^nr` for which `ρ_a` at `K` and the coefficient
   comparison `chartNearbyCyclesCoefficientMap f₂ α` of `Ψ₂` at `Ra_* K` are invertible. Then
   for every morphism of triangles `θ` with coefficients `Λ` at `K` satisfying
   `IsVanishingCyclesProperExchange`, there is a morphism of triangles `θ'` with coefficients
   `Λ'` at `T_α K` satisfying `IsVanishingCyclesProperExchange`, whose third component
   corresponds to that of `θ`:
   `IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K θ₃ θ'₃`. With part 3 this says that
   all three components of `θ'` correspond to those of `θ` under the coefficient comparisons of
   the triangles. For `α` a finite reduction `𝒪_L ⟶ 𝒪_L ⧸ (ℓⁿ)` it gives, for each integral
   exchange of triangles, a finite exchange of triangles that is its reduction. For
   `𝒪_L ⟶ L` and `L ⟶ ℚ̄_ℓ` it gives exchanges of triangles that are its rationalization. Part 3
   of `VanishingCyclesAdicProperExchangeStatement` states these cases, in which the two
   hypotheses hold.

`VanishingCyclesFiniteProperExchangeStatement` takes a finite discrete ring `T` of coefficients.
Take a morphism of chart models over a proper `a` whose special-fibre square `hi` and generic
square are cartesian. For every `K` on `X₁^nr` that is bounded below of étale origin, the
morphism of triangles of part 1 exists with all three components invertible. The first is proper
base change. The second is weil-conjectures'
`NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_finiteCoefficient`
(`SixFunctors.NearbyCycles.ProperExchangeFinite`), whose hypotheses are those of the statement.
The generic inclusion of a chart model is affine, so it is quasi-compact and quasi-separated.

`VanishingCyclesAdicProperExchangeStatement` is the proper exchange for `ℓ`-adic coefficients,
the passage from the finite reductions to the integral and rational levels described under the
§4.4 table of the design note. Take a prime `ℓ` different from the characteristic of `k`, and
assume that `R^nr` is a discrete valuation ring. This is asserted, for finite `k`, by the
Library statement `StrictTargetTraitGaloisStatement`; this module does not prove it. Take two
charts whose strict charts are locally of finite type and quasi-compact over `R^nr`, and a
morphism of their models over a proper `a` whose special-fibre square `hi` and generic square
are cartesian. The statement has three parts.

1. Integral level. For a finite extension `L` of `ℚ_ℓ` in `ℚ̄_ℓ` and every complex `K` on
   `X₁^nr` with `𝒪_L`-coefficients that is derived complete (`derivedCompleteIntegers`) and
   bounded constructible (`boundedConstructible`), the morphism of triangles of part 1 of
   `VanishingCyclesProperExchangeStatement` exists with all three components invertible.
2. Rational level. For every bounded constructible complex `K` on `X₁^nr` with
   `ℚ̄_ℓ`-coefficients, the same holds.
3. Reductions and rationalization of an integral exchange. Take maps `S₁` and `S₂` on the
   vanishing cycles of the two charts with `IsSystem`, a finite extension `L`, a derived
   complete bounded constructible complex `K` with `𝒪_L`-coefficients, and a morphism of
   triangles `θ` at `K` satisfying `IsVanishingCyclesProperExchange`. Then:
   - for every `n` there is a morphism of triangles `θₙ` with coefficients `𝒪_L ⧸ (ℓⁿ)` at the
     reduction of `K`, satisfying `IsVanishingCyclesProperExchange`, whose third component
     corresponds to `θ₃` under `IsProperExchangeCoefficientCompatible` for the reduction
     `𝒪_L ⟶ 𝒪_L ⧸ (ℓⁿ)`;
   - there is a morphism of triangles `θ_L` with coefficients `L` at `L ⊗ K`, satisfying
     `IsVanishingCyclesProperExchange`, whose third component corresponds to `θ₃` for
     `𝒪_L ⟶ L`;
   - there is a morphism of triangles `θ_E` with coefficients `ℚ̄_ℓ` at the rationalization
     `ladicRationalization ℓ L` of `K`, satisfying `IsVanishingCyclesProperExchange`, whose
     third component corresponds to that of `θ_L` for `L ⟶ ℚ̄_ℓ`, and whose three components
     are invertible.

   So the exchange of triangles at an integral model reduces to exchanges of triangles of the
   finite levels and rationalizes to an exchange of triangles for `ℚ̄_ℓ`-coefficients, on all
   three vertices. These are the cases of part 4 of `VanishingCyclesProperExchangeStatement`
   in which its two hypotheses hold. For the reductions, `ρ_a` is invertible at every complex
   (weil-conjectures' `isIso_derivedLowerStarIntegersModPowReduction`), and the coefficient
   comparison of `Ψ₂` is invertible at every complex, by the same theorem for the generic
   inclusion `j` and `NearbyCyclesModel.isIso_extendScalarsComparison`. For `𝒪_L ⟶ L` and
   `L ⟶ ℚ̄_ℓ`, the complexes `K` and `L ⊗ K` are bounded below, the proper map `a` and the
   affine map `j` are quasi-compact and quasi-separated, and `Lε^* Ra_*` preserves bounded below
   complexes. So `ρ_a` and the coefficient comparison of `Ψ₂` are invertible by weil-conjectures'
   `isIso_derivedPushHom_app_padicIntegers_of_isGE` and
   `isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`. These two theorems are
   stated for the comparison `derivedPushHom` of flat coefficient changes, which is the same
   mate as `derivedUpperStarExtendScalarsPushHom`; the Library module
   `Langlands.Correspondence.Laumon.NearbyCycleCoefficients` uses them in the same way. The
   first two components of `θ_E` are the maps `β` and `χ` with `ℚ̄_ℓ`-coefficients at the
   rationalization of `K`. By the two identities of part 3 of
   `VanishingCyclesProperExchangeStatement`, they are identified with the rationalizations of
   the maps `β` and `χ` at `K`, which are invertible by part 1. The comparisons used in this
   identification are invertible: `ρ_a` and the comparison of `Ψ₂` as above, and `ρ_{a'}` and
   the comparisons of `Li₁^*` and `Ψ₁` by the same two theorems, since `a'` is proper as a base
   change of `a` and the complexes `Li₁^* K` and `Ψ₁(K)` are bounded below. The third
   component of `θ_E` is then invertible.

At the integral level the two prescribed components are maps between derived complete
complexes: the pullback along `ε` is a restriction along a weakly étale map, direct images
preserve derived completeness, and the pullback along the closed immersion `i` preserves limits.
A map of derived complete complexes is invertible when its reduction modulo `ℓ` is. For a
reduction `α : 𝒪_L ⟶ 𝒪_L ⧸ (ℓⁿ)` the maps `ρ_a` and `ρ_{a'}` are invertible, because
`𝒪_L ⧸ (ℓⁿ)` is the cone of `ℓⁿ` on `𝒪_L`, and the coefficient comparisons of `Ψ` are invertible
by the Library statement `NearbyCyclesReductionStatement`. So by part 3 of
`VanishingCyclesProperExchangeStatement` the reductions of the two components are the
components for the reduction of `K`. That reduction is bounded below of étale origin, and its
components are invertible by `VanishingCyclesFiniteProperExchangeStatement`. For the base change
map, weil-conjectures has this passage as the theorem
`isIso_baseChangeMap_app_of_isProper_of_isDerivedAdicComplete`
(`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperComplete`). Its hypotheses are a
cartesian square with a proper map, pullbacks along the other two maps that preserve countable
products, and a bounded below derived `ℓ`-adically complete `𝒪_L`-complex whose first derived
reduction is of étale origin.

At the rational level, `K` has a derived complete bounded constructible model `K₀` over some
`𝒪_L` by the Library statement `NearbyCyclesIntegralModelStatement`, since `X₁^nr` is
noetherian. For `α : 𝒪_L ⟶ ℚ̄_ℓ` the maps `ρ_a` and `ρ_{a'}` are invertible on bounded below
complexes, because `a` and `a'` are quasi-compact and quasi-separated, and the coefficient
comparisons of `Ψ` are invertible on bounded below complexes by
`NearbyCyclesRationalizationStatement`. So by part 3 of
`VanishingCyclesProperExchangeStatement` the maps `β` and `χ` for `K` are the rationalizations
of those for `K₀`, which are invertible by the integral level. When the
target model is a trait model over the complete trait `Spec k'⟦t⟧` of weil-conjectures
(`NearbyCyclesModel.IsTraitModel`), the invertibility of `χ` on bounded constructible
`ℚ̄_ℓ`-complexes is weil-conjectures' theorem
`NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_of_isNoetherian`
(`TraceFormula.Specialization.NearbyProperExchangeNoetherian`). Its other hypotheses are that
`ℓ` is invertible in `k'`, that the target scheme is noetherian over a field in which `ℓ` is
invertible, that the source model has noetherian total space and generic fibre, closed special
fibre and affine generic inclusion, that the map is proper, and that the two squares are
cartesian.

`VanishingCyclesTraitChangeStatement` is change of strictly henselian trait for `Φ`. The
comparison of nearby cycles is SGA 4½, *Th. finitude*, Proposition 3.7, p. 247. There the
statement is for a surjective morphism of strictly local traits and étale sheaves with torsion
prime to the residue characteristic. Here the morphism of traits is `Spec R₂ ⟶ Spec R^nr` for an
injective local map `ι'`, which is surjective. The statement is made with a finite discrete
ring `T` of coefficients in which the residue characteristic `p` of `R^nr` is invertible, for
complexes of étale origin. The statement assumes that `R^nr` is a strictly henselian discrete
valuation ring. This is asserted, for finite `k`, by the Library statement
`StrictTargetTraitGaloisStatement`; this module does not prove it. It also assumes that
`X^nr ⟶ S^nr` is locally of finite type, quasi-compact and separated. Then take the following
data.

- An injective local map `ι' : R^nr ⟶ R₂` to another strictly henselian discrete valuation
  ring, with `𝔪_{R₂} = ι'(𝔪_{R^nr}) R₂`.
- An algebraically closed field `Ω₂` algebraic over `R₂`, with `c : Ω_a ⟶ Ω₂` compatible with
  `ι'`.
- A separably closed field `κ` with `b₂ : R₂ ⟶ κ` of kernel `𝔪_{R₂}`.
- A model `selfNearbyModel j i` over `R₂`, with total space `Z`, and a morphism `ψ` to `M_a`
  over `gt : Z ⟶ X^nr` and `gs`, whose map of total spaces `ψ.total` is `gt`. The source of
  `M_a` and its total space are both `X^nr`, and this hypothesis says that the complex is pulled
  back along the map of total spaces, as in the diagram of Proposition 3.7, where one map of
  total spaces induces the maps of both fibres and pulls back the sheaf. The special-fibre
  square `sq` is the square of `i`, `gs`, `gt` and the special inclusion of `M_a`. The generic
  and special squares of the model are cartesian over `Spec Ω₂ ⟶ Spec R₂ ⟵ Spec κ`, and the
  square of `gt` over `Spec ι'` is cartesian. The generic maps are compatible with `c`.

Then, for every `K` on `X^nr` whose restriction to the generic fibre of `M_a` is bounded below of
étale origin, some morphism from the pullback along `gs` of the triangle of `M_a` at `K` to the
chosen triangle on `selfModelSpecialization` at `L(gt)^* K` has two prescribed components. The
first is the pullback comparison of `sq`. The second is the pullback exchange of `ψ`. The
second and third components are invertible. The second is invertible by weil-conjectures'
`AlgebraicGeometry.ProEtale.CondensedRing.isIso_pullbackExchange_app_of_isPullback_trait_finite`
(`SixFunctors.NearbyCycles.TraitChangeFiniteCoefficient`), whose hypotheses these are, for
`N = M_a`. The theorem needs an algebraically closed generic field, and this is the reason for
`M_a` (`NearbyGenericFibre`). The third component then comes from the specialization triangle.
The comparison with the complete strict trait `Spec k̄[[t']]` is the case `R₂ = k̄[[t']]` with
`ι'` the completion map. This module does not construct that map. Laumon (2.5.2), p. 165, is a
different compatibility: there the local Fourier transforms commute with the simultaneous
extension of the constants of the source and of the target along `k ⊂ k₁ ⊂ k̄`. On the strict
charts that extension is the subject of the Library module
`Langlands.Correspondence.Laumon.StrictTraitBaseChange`.

`StrictIdentityTraitCyclesStatement` is about the identity chart of the end trait,
`f = 𝟙 (Spec (endRing k))` with `ι = endStrictRingHom k`, and a finite discrete coefficient ring
`T` in which the characteristic of `k` is invertible. For the tensor unit `Λ` it has three
parts.

1. Specialization `Li^* Λ ⟶ ΨΛ` is an isomorphism. So `ΨΛ = Λ[0]`, and specialization is the
   identity under this identification.
2. `ΦΛ = 0`.
3. Under specialization, the action on `ΨΛ` corresponds to the trivial action on `Λ[0]`, which
   is given by the unit isomorphisms of the pullbacks.

This is SGA 7 XIII, (2.1.2.3) and Proposition (2.1.4), pp. 99–100, for the identity map of a
henselian trait. The strict-local generic fibre is `Spec Ω_s`, whose cohomology with constant
coefficients `T` is `T[0]`. On the complete strict trait `Spec k'⟦t⟧` of a separably closed field
`k'`, the same check is weil-conjectures' theorem
`NearbyCyclesModel.isIso_unit_traitGenericModel`
(`TraceFormula.Specialization.TraitChangeTrait`): the specialization unit of that trait, as a
model of its geometric generic point, is invertible, for every coefficient ring. The two checks
correspond under SGA 4½, *Th. finitude*, Proposition 3.7, for the surjective morphism of
strictly local traits to the completion and torsion prime to the residue characteristic.

## Why the existence statements hold

For the comparisons between charts and traits (proper exchange, pointed restriction and trait
change), the square of the first two components commutes. For the proper exchange, both
models are chart models and the map of total spaces is the map `a` of the complexes; the
square is the pushforward conjunct of `NearbySpecializationNaturalityStatement`. That statement
does not cover the other two comparisons, whose second model is not a chart model: the strict
localization at a point for the pointed restriction, and `selfNearbyModel j i` for the change
of trait. For these the square is proved by the same argument applied to the model at hand.
Specialization is the special-fibre pullback of the unit of `Lj^* ⊣ Rj_*`, and the pullback
exchange and the restriction to the strict localization are mates of the identification of
the two composite generic pullbacks. The unit of the new generic inclusion composed with the
mate is the pullback of the old unit, by the unit identity of mates. For the change of trait
this uses that the map of total spaces is `gt`. A morphism of triangles then exists by the
axioms of a triangulated category, and its third component is invertible when the first two
are. The
invertibility of the second component in the finite cases is the cited weil-conjectures
theorem, and in the `ℓ`-adic cases it is obtained as described under
`VanishingCyclesAdicProperExchangeStatement`.

For the system of maps on one chart, the axioms of a triangulated category are not enough: they
give each map, and no relation between the maps. The cone has to be formed functorially, as in
SGA 7 XIII (1.4.2). The derived categories here are the homotopy categories of stable
enhancements (complexes up to quasi-isomorphism), and the functors `Li^*`, `Rj_*`, `Lε^*`, the
pullbacks along the automorphisms `s_σ` and the extensions of scalars `T_a` come from exact
functors of the enhancements. Specialization is a natural transformation there, and the
exchanges that define the action on `Ψ`, the coefficient comparison and the generic-fibre
comparison are natural transformations compatible with specialization. The cofiber of
specialization in the enhancement is then a functor `Φ'` with a functorial distinguished
triangle. The compatible transformations induce on `Φ'` an action satisfying the unit and
composition laws, coefficient comparisons and generic-fibre comparisons, with all the
naturality, equivariance and transitivity relations of `IsSystem`, since these hold for `Li^*`
and for `Ψ` compatibly with specialization. Those relations for `Ψ` are the Library statements
`NearbyStalkGaloisStatement`, `NearbySpecializationNaturalityStatement`,
`NearbyCyclesCoefficientNaturalityStatement` and `NearbyGenericFibreComparisonStatement`. For
each `Λ` and `K` the chosen `Φ(K)` is isomorphic to `Φ'(K)` by an isomorphism of triangles that
is the identity on the first two vertices, and likewise for `M_a`. Fix one such isomorphism for
each `Λ` and `K`. Transporting the maps of `Φ'` along these isomorphisms gives a
`VanishingCyclesMaps` with `IsSystem`: every relation of `IsSystem` is an equation between
composites of the transported maps, in which the chosen isomorphisms cancel. The third
components are invertible where stated because the first two are.

The correspondence of third components in part 4 of `VanishingCyclesProperExchangeStatement`
is obtained by transport along the coefficient comparisons of the triangles. For the second
chart, part 1 of `S₂.IsCoefficientCompatible` at `Ra_* K` and part 1 of `S₂.IsFunctorial` for
`ρ_a` give a morphism of triangles `γ` from `T_α` of the triangle of `Ra_* K` to the triangle of
`Ra_* T_α K`, with components `P_{i₂} ≫ Li₂^*(ρ_a)`, `c₂ ≫ Ψ₂(ρ_a)` and
`S₂.coeff ≫ Φ₂(ρ_a)`. Under the two hypotheses of part 4 the three components are invertible:
the first because `P_{i₂}` and `ρ_a` are, the second by hypothesis, and the third by part 2 of
`S₂.IsCoefficientCompatible` and because `S₂.map` preserves identities and composition. For the
first chart, `ρ_{a'}` is a natural transformation of triangulated functors, as the mate of the
isomorphism `derivedUpperStarExtendScalarsIso`, which commutes with the shifts. Applied to the
triangle of `K` and followed by `Ra'_*` of the morphism of part 1 of
`S₁.IsCoefficientCompatible`, it gives a morphism of triangles `δ` from `T_α Ra'_*` of the
triangle of `K` to `Ra'_*` of the triangle of `T_α K`, with components `ρ_{a'} ≫ Ra'_*(P_{i₁})`,
`ρ_{a'} ≫ Ra'_*(c₁)` and `ρ_{a'} ≫ Ra'_*(S₁.coeff)`. Put `θ' = γ⁻¹ ≫ T_α(θ) ≫ δ`. Its first two
components are `β` and `χ` with coefficients `Λ'`, by the two identities of part 3. Its third
component satisfies `IsProperExchangeCoefficientCompatible` by construction.

## External declarations

The weil-conjectures commit is `a25955cde4f85f67bef3149a6efc3efe20c22132`. There `#print axioms`
reports `[propext, Classical.choice, Quot.sound]` for every definition, structure, lemma,
instance and statement of this module. It reports the same three axioms for every external
declaration named in this section, with three exceptions that depend on no axioms: the
weil-conjectures class `IsStrictlyHenselianLocalRing`, and Mathlib's `CategoryTheory.eqToHom`
and `CategoryTheory.Mod`. The main operations and theorems are the following.

- The triangles are Mathlib's `CategoryTheory.Pretriangulated.Triangle`
  (`Mathlib.CategoryTheory.Triangulated.Basic`), formed by `Triangle.mk`. The chosen triangle
  comes from `CategoryTheory.Pretriangulated.distinguished_cocone_triangle`
  (`Mathlib.CategoryTheory.Triangulated.Pretriangulated`), a field of the class `Pretriangulated`.
  A functor acts on triangles by `CategoryTheory.Functor.mapTriangle`
  (`Mathlib.CategoryTheory.Triangulated.Functor`). The existence of morphisms of triangles and
  the invertibility of third components named in the text are
  `CategoryTheory.Pretriangulated.complete_distinguished_triangle_morphism` and
  `CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂`; no declaration of this module uses them.
- The long exact sequence uses `DerivedCategory.homologyFunctor`
  (`Mathlib.Algebra.Homology.DerivedCategory.HomologySequence`), its shifts
  `CategoryTheory.Functor.shift` (`Mathlib.CategoryTheory.Shift.ShiftSequence`), the connecting
  map `CategoryTheory.Functor.homologySequenceδ`
  (`Mathlib.CategoryTheory.Triangulated.HomologicalFunctor`) and exactness
  `CategoryTheory.ShortComplex.Exact`.
- The base change maps are formed with `CategoryTheory.mateEquiv`
  (`Mathlib.CategoryTheory.Adjunction.Mates`). The unit law of the action uses
  `CategoryTheory.eqToHom`.
- The derived pullback written `L((g)^*⟦Λ⟧)` is the total left derived functor
  `CategoryTheory.Functor.leftDerivedFunctor`
  (`CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs`, scoped notation `L(F)`) of the
  pullback of module objects `AlgebraicGeometry.ProEtale.CondensedRing.upperStar`
  (`SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs`, scoped notation `(g)^*⟦Λ⟧`). The
  derived direct image written `R((g)_*⟦Λ⟧)` is `CategoryTheory.Functor.rightDerivedFunctor`
  (`CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs`, scoped notation `R(F)`) of
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` (scoped notation `(g)_*⟦Λ⟧`, in the module
  of `upperStar`). These functors act on triangles through the instances
  `commShift_leftDerivedUpperStar` and `commShift_rightDerivedLowerStar`
  (`SixFunctors.ProEtale.ModuleObject.Derived.Localizing`). The derived extension of scalars
  `L(Mod.extendScalars (coefficientMap a Y))` acts through
  `CategoryTheory.Mod.commShift_leftDerivedExtendScalars`
  (`CategoryTheory.ModuleObjects.DerivedExtendScalarsTriangulated`).
- The derived categories are those of the local instance
  `HasDerivedCategory.ofIsGrothendieckAbelian`
  (`CategoryTheory.GrothendieckAbelian.HasDerivedCategory`), installed with priority 20000 by the
  `attribute [local instance 20000]` line. The `attribute [-instance]` line removes the monoidal
  instances `CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric`
  (`CategoryTheory.ProEtaleCoefficients.RegularScalarExtensionMultiplication`) from instance
  search in this file, as in the Library module `Langlands.Correspondence.Laumon.NearbyCycles`.
- In the namespace `AlgebraicGeometry.ProEtale.CondensedRing`: the models `NearbyCyclesModel`
  and their morphisms `NearbyCyclesModel.Hom`, with the nearby-cycle functor
  `NearbyCyclesModel.nearbyCycles` (`SixFunctors.NearbyCycles.Basic`); the exchanges
  `NearbyCyclesModel.Hom.pullbackExchange` and `NearbyCyclesModel.Hom.pushforwardExchange` and
  the special-fibre square `NearbyCyclesModel.Hom.commSq_i` (`SixFunctors.NearbyCycles.Exchange`);
  the specialization map `NearbyCyclesModel.twistSpecializationMap`
  (`TraceFormula.Specialization.NearbyCyclesTateTwist`); the adjunction
  `derivedUpperStarLowerStarAdjunction` and the composition isomorphism
  `leftDerivedUpperStarComp` (`SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`);
  `pullbackSquareComparison` (`SixFunctors.ProEtale.ModuleObject.Derived.Localizing`),
  `leftDerivedUpperStarCompOfEq` (`SixFunctors.NearbyCycles.HomComp`), `leftDerivedUpperStarId`
  (`SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence`),
  `leftDerivedUpperStarUnitIso` (`SixFunctors.ProEtale.ModuleObject.Derived.Monoidal`) and
  `derivedUpperStarExtendScalarsIso`
  (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPull`); its mate
  `derivedUpperStarExtendScalarsPushHom` (`SixFunctors.ProEtale.ModuleObject.NonFlatPullCube`)
  and the coefficient comparison `NearbyCyclesModel.extendScalarsComparison` of a model
  (`SixFunctors.NearbyCycles.KunnethCoefficientChange`).
- The coefficients: `AlgebraicGeometry.ProEtale.condensedRingObj`
  (`SixFunctors.ProEtale.ModuleObject.Basic`), `AlgebraicGeometry.ProEtale.coefficientMap`
  (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients`), `CategoryTheory.Mod.extendScalars`
  (`CategoryTheory.ModuleObjects.ExtendScalars`) and the finite coefficient ring
  `Profinite.continuousMapRingObj` (`CategoryTheory.RingObjects.Condensed.ContinuousMap`). The
  complexes of étale origin are `AlgebraicGeometry.ProEtale.DerivedCategory.plusEtaleOrigin`
  (`SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison`), read through
  `AlgebraicGeometry.ProEtale.finiteCoefficientDerivedEquivalence`
  (`SixFunctors.ProEtale.ModuleObject.FiniteComparison.Derived`). The coefficient categories are
  built from Mathlib's `AlgebraicGeometry.Scheme.ProEt.topology` and `CategoryTheory.Mod`.
- The `ℓ`-adic coefficients of `VanishingCyclesAdicProperExchangeStatement`:
  `Profinite.padicIntegersRingObj` and `Profinite.padicAlgClRingObj`
  (`CategoryTheory.RingObjects.Condensed.EllAdic`), with the finite subextensions
  `PadicAlgCl.FiniteIntermediateField` (`CategoryTheory.RingObjects.EllAdic`) of Mathlib's
  `PadicAlgCl`. The hypotheses on the complexes are
  `AlgebraicGeometry.ProEtale.boundedConstructible`
  (`ConstructibleSheaf.ProEtaleModule.DerivedCategory`) and
  `AlgebraicGeometry.ProEtale.derivedCompleteIntegers`
  (`SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic`). The coefficient rings and
  changes of its third part are `Profinite.integersModPowRingObj` and
  `Profinite.padicIntegersRingObjToIntegersModPow`
  (`CategoryTheory.RingObjects.Condensed.IntegersModPow`),
  `AlgebraicGeometry.ProEtale.padicIntegersRingObjToContinuousMapRingObj`
  (`CategoryTheory.ModuleObjects.EllAdicRationalization`) and
  `Profinite.padicSubfieldRingObjToPadicAlgCl`
  (`CategoryTheory.RingObjects.Condensed.FiniteSubextension`), and the rationalization functor
  is the Library's `ladicRationalization`.
- The strict localization: `AlgebraicGeometry.Scheme.strictLocalizationToBase`
  (`AlgebraicGeometry.Sites.StrictHenselization`) and the lemma
  `AlgebraicGeometry.Scheme.spec_map_strictHenselizationEval_comp_strictLocalizationToBase`
  (`AlgebraicGeometry.Sites.StrictHenselizationLocal`), used in `strictLocalStalkIso`. The class
  `IsStrictlyHenselianLocalRing` is declared in the weil-conjectures module
  `WeilConjectures.Mathlib.RingTheory.Henselian`.
- The theorems of weil-conjectures cited in the text are the following, in the namespace
  `AlgebraicGeometry.ProEtale.CondensedRing`. No declaration of this module uses them.
  - `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_finiteCoefficient`
    (`SixFunctors.NearbyCycles.ProperExchangeFinite`) and
    `isIso_pullbackExchange_app_of_isPullback_trait_finite`
    (`SixFunctors.NearbyCycles.TraitChangeFiniteCoefficient`), for the invertibility of the
    second components with finite coefficients.
  - `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_of_isNoetherian`
    (`TraceFormula.Specialization.NearbyProperExchangeNoetherian`) and
    `isIso_baseChangeMap_app_of_isProper_of_isDerivedAdicComplete`
    (`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperComplete`), for the `ℓ`-adic
    proper exchange.
  - `isIso_derivedLowerStarIntegersModPowReduction`
    (`SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullCompatible`),
    `isIso_derivedPushHom_app_padicIntegers_of_isGE`
    (`SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso`),
    `isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`
    (`SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite`) and
    `NearbyCyclesModel.isIso_extendScalarsComparison`
    (`SixFunctors.NearbyCycles.KunnethCoefficientChange`), for the invertibility of the
    coefficient comparisons in part 3 of `VanishingCyclesAdicProperExchangeStatement`.
  - `derivedUpperStarExtendScalarsIso_cube` (`SixFunctors.ProEtale.ModuleObject.NonFlatPullCube`)
    and `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`
    (`SixFunctors.NearbyCycles.KunnethCoefficientChange`), with
    `CategoryTheory.mateEquiv_app_cube` (`CategoryTheory.Adjunction.MateCube`, in the namespace
    `CategoryTheory`), for the compatibility of the proper exchange with coefficient changes.
  - `NearbyCyclesModel.isIso_unit_traitGenericModel`
    (`TraceFormula.Specialization.TraitChangeTrait`), for the identity trait.

The following list gives every weil-conjectures constant that occurs in the elaborated types
and values of the declarations of this module, the types of the fields of
`VanishingCyclesMaps`, the proof of `chosenCoconeTriangle_distinguished` and the proof terms
inside the definitions included. The constants are listed by the
weil-conjectures module that declares them, and the module names are given without their prefix
`WeilConjectures`. Besides the operations above, these are the instances that instance search
selects (sheaf and module-object categories, their monoidal, abelian and Grothendieck abelian
structures, sheafification and resolutions) and auxiliary proof terms `_proof_n`. Each of them
reports `[propext, Classical.choice, Quot.sound]`, except `IsStrictlyHenselianLocalRing`, which
depends on no axioms.

- `Algebra.Homology.RingedCoefficientProjection.RingedCoefficientProjectionDataSupplement`: in
  `SheafOfModules.RingedCoefficientProjection`, `cachedSheafifyModules` and
  `cachedWeakSheafifyModules`.
- `AlgebraicGeometry.CondensedClosedSupportAdjunction`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `supportModules` with `_proof_1` and `_proof_2` and
  `supportModules_grothendieck`.
- `AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `cachedExactSequential` (private),
  `cachedModulePreadditive` (private), `cachedTensorLeftSequential` (private) and
  `cachedTensorRightSequential` (private).
- `AlgebraicGeometry.InternalDerivedScalarComparisons`: in
  `AlgebraicGeometry.ProEtale.QuotientChange`, `Modules` with `_proof_1` and `_proof_2` and
  `extension` with `_proof_1` and `_proof_2`.
- `AlgebraicGeometry.InternalSectionTotalComparison`: in
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison`, `coefficientMonoid` with `_proof_1` and
  `_proof_2`.
- `AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness`: in `AlgebraicGeometry.Scheme`,
  `proEtaleSiteSmall` (private).
- `AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence`: in
  `AlgebraicGeometry.ProEtale.QuotientChange`, `extension_kflat` (private), `module_tensor_four`
  (private), `module_tensor_left` (private) and `module_tensor_right` (private).
- `AlgebraicGeometry.SectionRepresentativeTensorArrow`: in
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison`, `compactInternalDerivedCategory` and
  `compactInternalDerivedMonoidalStruct`.
- `AlgebraicGeometry.Sites.StrictHenselization`: in `AlgebraicGeometry.Scheme`,
  `strictHenselization`, `strictLocalization` and `strictLocalizationToBase`.
- `AlgebraicGeometry.Sites.StrictHenselizationLocal`: in `AlgebraicGeometry.Scheme`,
  `spec_map_strictHenselizationEval_comp_strictLocalizationToBase` and `strictHenselizationEval`.
- `CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs`: in `CategoryTheory.Functor`,
  `PreservesKFlatQuasiIso` and `leftDerivedFunctor`.
- `CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs`: in `CategoryTheory.Functor`,
  `rightDerivedFunctor`.
- `CategoryTheory.GrothendieckAbelian.HasDerivedCategory`: in `HasDerivedCategory`,
  `ofIsGrothendieckAbelian`.
- `CategoryTheory.GrothendieckAbelian.HasSheafify`: in `CategoryTheory.GrothendieckTopology`,
  `hasSheafify_proEtTopology`.
- `CategoryTheory.GrothendieckAbelian.KInjectiveResolution`: in `CategoryTheory.Abelian`,
  `hasKInjectiveResolutions_of_isGrothendieckAbelian`.
- `CategoryTheory.GrothendieckAbelian.Monoidal.Defs`: in `AlgebraicGeometry.ProEtale`,
  `sheafBraidedCategory`, `sheafMonoidalCategory` and `sheafSymmetricCategory`; in
  `CategoryTheory.GrothendieckTopology`, `braidedCategory_sheaf_of_essentiallySmall` and
  `monoidalCategory_sheaf_of_essentiallySmall` with `_proof_1` and `_proof_2`.
- `CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution`: in `AlgebraicGeometry.ProEtale`,
  `hasFunctorialFlatResolution_sheaf`.
- `CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits`: in `AlgebraicGeometry.ProEtale`,
  `preservesColimitsOfSize_tensorLeft_sheaf`, `preservesColimitsOfSize_tensorRight_sheaf`,
  `preservesFiniteColimits_tensorLeft_sheaf` and `sheafMonoidalClosed`.
- `CategoryTheory.GrothendieckAbelian.Sheaf`: in `CategoryTheory.GrothendieckTopology`,
  `isGrothendieckAbelian_sheaf_proEtTopology`.
- `CategoryTheory.InternalSectionTensorComparison`: in `CategoryTheory.InternalAbelianSheafModule`,
  `comparison_essentiallySmall`.
- `CategoryTheory.ModuleObjects.DerivedCategory`: in `CategoryTheory.Mod`,
  `derivedMonoidalCategory`.
- `CategoryTheory.ModuleObjects.DerivedExtendScalars`: in `CategoryTheory.Mod`,
  `hasExactColimitsOfShape_int` and `preservesKFlatQuasiIso`.
- `CategoryTheory.ModuleObjects.DerivedExtendScalarsTriangulated`: in `CategoryTheory.Mod`,
  `commShift_leftDerivedExtendScalars`.
- `CategoryTheory.ModuleObjects.EllAdicRationalization`: in `AlgebraicGeometry.ProEtale`,
  `instIsMonHomSheafProfiniteCoherentTopologyAbPadicIntegersRingObjToContinuousMapRingObj` and
  `padicIntegersRingObjToContinuousMapRingObj`.
- `CategoryTheory.ModuleObjects.ExtendScalars`: in `CategoryTheory.Mod`, `extendScalars` and
  `instAdditiveExtendScalars`.
- `CategoryTheory.ModuleObjects.GrothendieckAbelian`: in `CategoryTheory.Mod`,
  `hasFunctorialFlatResolution`, `instIsGrothendieckAbelian_weilConjectures` and `monoidalClosed`.
- `CategoryTheory.ModuleObjects.Monoidal`: in `CategoryTheory.Mod`,
  `instMonoidalPreadditive_weilConjectures` and `monoidalCategory`.
- `CategoryTheory.ModuleObjects.Symmetric`: in `CategoryTheory.Mod`, `braidedCategory`.
- `CategoryTheory.Monoidal.Mod.Abelian`: in `CategoryTheory.Mod`, `instAbelian`, `instPreadditive`
  and `instPreservesFiniteColimitsTensorLeft_weilConjectures`.
- `CategoryTheory.Monoidal.Mod.Limits`: in `CategoryTheory.Mod`,
  `instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`.
- `CategoryTheory.RingObjects.Ab`: in `AddCommGrpCat`, `monoidalCategory`, `monoidalClosed`,
  `monoidalPreadditive` and `symmetricCategory`.
- `CategoryTheory.RingObjects.Condensed.ContinuousMap`: in `Profinite`, `continuousMapRingObj` with
  `_proof_1`, `continuousMapRingSheaf` with `_proof_1` and `isCommMonObj_continuousMapRingObj`.
- `CategoryTheory.RingObjects.Condensed.EllAdic`: in `Profinite`, `isCommMonObj_padicAlgClRingObj`,
  `isCommMonObj_padicIntegersRingObj`, `padicAlgClCondensedRing`, `padicAlgClRingObj`,
  `padicIntegersCondensedRing` and `padicIntegersRingObj` with `_proof_1` and `_proof_2`.
- `CategoryTheory.RingObjects.Condensed.FiniteSubextension`: in `Profinite`,
  `instIsMonHomSheafCoherentTopologyAbPadicSubfieldRingObjToPadicAlgCl` and
  `padicSubfieldRingObjToPadicAlgCl`.
- `CategoryTheory.RingObjects.Condensed.IntegersModPow`: in `Profinite`,
  `instIsMonHomSheafCoherentTopologyAbPadicIntegersRingObjToIntegersModPow`,
  `integersModPowRingObj`, `isCommMonObj_integersModPowRingObj` and
  `padicIntegersRingObjToIntegersModPow`.
- `CategoryTheory.RingObjects.EllAdic`: in `PadicAlgCl`, `FiniteIntermediateField` and
  `finiteIntermediateFieldValued._proof_7`.
- `CategoryTheory.RingObjects.RingPresheaf`: in `CategoryTheory.Sheaf`, `monObj_sheafCompose_obj`.
- `ConstructibleSheaf.ProEtaleModule.DerivedCategory`: in `AlgebraicGeometry.ProEtale`,
  `boundedConstructible`.
- `FromJoel.Algebra.Homology.DerivedCategory.DerivabilityStructureKInjectives`: in
  `CategoryTheory.Abelian`, `HasKInjectiveResolutions`.
- `FromJoel.CategoryTheory.Abelian.Flat.Basic`: in `CategoryTheory.Abelian`,
  `HasFunctorialFlatResolution`.
- `Mathlib.Algebra.Category.ModuleCat.AB`: in `ModuleCat`, `isGrothendieckAbelian_of_commRing`.
- `Mathlib.CategoryTheory.Monoidal.Braided.Basic`: in `CategoryTheory.BraidedCategory`,
  `preservesColimitsOfShape_flip_curriedTensor_obj`.
- `Mathlib.CategoryTheory.Sites.Monoidal`: in `CategoryTheory.Sheaf`, `monoidalPreadditive`.
- `Mathlib.RingTheory.Henselian`: in the root namespace, `IsStrictlyHenselianLocalRing` and
  `IsStrictlyHenselianLocalRing.toHenselianLocalRing`.
- `Mathlib.RingTheory.RegularLocalRing.Defs`: in `IsRegularLocalRing`, `isDomain`.
- `NumberTheory.Padics.IntegersModPow`: in `PadicAlgCl`, `instCommRingIntegersModPow`,
  `instIsTopologicalRingIntegersModPow`, `instTopologicalSpaceIntegersModPow` and `integersModPow`.
- `SixFunctors.NearbyCycles.Basic`: in `AlgebraicGeometry.ProEtale.CondensedRing`,
  `NearbyCyclesModel`, `NearbyCyclesModel.Hom`, `NearbyCyclesModel.Hom.generic`,
  `NearbyCyclesModel.Hom.total`, `NearbyCyclesModel.generic`, `NearbyCyclesModel.i`,
  `NearbyCyclesModel.j`, `NearbyCyclesModel.mk`, `NearbyCyclesModel.nearbyCycles`,
  `NearbyCyclesModel.total` and `NearbyCyclesModel.ε`.
- `SixFunctors.NearbyCycles.Exchange`: in `AlgebraicGeometry.ProEtale.CondensedRing`,
  `NearbyCyclesModel.Hom.commSq_i`, `NearbyCyclesModel.Hom.pullbackExchange` and
  `NearbyCyclesModel.Hom.pushforwardExchange`.
- `SixFunctors.NearbyCycles.HomComp`: in `AlgebraicGeometry.ProEtale.CondensedRing`,
  `leftDerivedUpperStarCompOfEq`.
- `SixFunctors.NearbyCycles.KunnethCoefficientChange`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `NearbyCyclesModel.extendScalarsComparison`.
- `SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison`: in
  `AlgebraicGeometry.ProEtale.DerivedCategory`, `plusEtaleOrigin`.
- `SixFunctors.ProEtale.ModuleObject.Basic`: in `AddCommGrpCat`, `hasFunctorialFlatResolution`; in
  `AlgebraicGeometry.ProEtale`, `condensedRingObj`, `isCommMonObj_condensedRingObj`,
  `laxBraided_upperStarFromPoint`, `upperStarFromPoint` and `pointLowerStar._proof_1`.
- `SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients`: in `AlgebraicGeometry.ProEtale`,
  `coefficientMap` with `_proof_1`.
- `SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPull`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `derivedUpperStarExtendScalarsIso`.
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `modulesFlat` (private).
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration`: in the root
  namespace, `essentiallySmallSelfInstance` (private).
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange`: in the root namespace,
  `finiteProperCache11` and `finiteProperCache9`.
- `SixFunctors.ProEtale.ModuleObject.Derived.Localizing`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `commShift_leftDerivedUpperStar`,
  `commShift_rightDerivedLowerStar` and `pullbackSquareComparison`.
- `SixFunctors.ProEtale.ModuleObject.Derived.Monoidal`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `leftDerivedUpperStarUnitIso`.
- `SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `derivedUpperStarLowerStarAdjunction`,
  `leftDerivedUpperStarComp`, `preservesKFlatQuasiIso_upperStar` and `cachedCoequalizers` (private).
- `SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `leftDerivedUpperStarId`.
- `SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic`: in `AlgebraicGeometry.ProEtale`,
  `derivedCompleteIntegers`.
- `SixFunctors.ProEtale.ModuleObject.FiniteComparison.Derived`: in `AlgebraicGeometry.ProEtale`,
  `finiteCoefficientDerivedEquivalence`.
- `SixFunctors.ProEtale.ModuleObject.NonFlatPullCube`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `derivedUpperStarExtendScalarsPushHom`.
- `SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `lowerStar`, `lowerStar_additive`, `upperStar` and
  `upperStar_additive`.
- `TraceFormula.Specialization.NearbyCyclesTateTwist`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `NearbyCyclesModel.twistSpecializationMap`.

The following list gives every Library constant that occurs in the same types and values, by
the Library module that declares it. The auxiliary proof terms `_proof_n` of these Library
declarations also occur and are not listed. Each listed constant reports
`[propext, Classical.choice, Quot.sound]`.

- `Langlands.Correspondence.Laumon.NearbyCycleCoefficients`: in `Langlands.Henniart.Laumon`,
  `coefficientChangeCompIso`, `ladicRationalization` and `proEtSheafSymmetricCategory`.
- `Langlands.Correspondence.Laumon.NearbyCycles`: in `Langlands.Henniart.Laumon`,
  `arithmeticNearbyStalk`, `chartNearbyCycles`, `nearbyCyclesAction`, `strictChart`,
  `strictChartGalois`, `strictChartGalois_projection`, `strictChartGeneric`,
  `strictChartGenericPoint`, `strictChartPoint`, `strictChartProjection`, `strictChartPullback`,
  `strictChartSpecial`, `strictChartSpecialGalois`, `strictChartStructure`,
  `strictLocalClosedPoint`, `strictLocalGenericFibre`, `strictLocalGenericInclusion`,
  `strictLocalGenericInput`, `strictLocalNearbyGerm`, `strictNearbyStalkRestriction`,
  `traitNearbyModel` and `traitNearbyModelGalois`.
- `Langlands.Correspondence.Laumon.NearbyGenericFibre`: in `Langlands.Henniart.Laumon`,
  `algebraicChartSpecialization`, `algebraicGenericClosure`, `algebraicNearbyCyclesAction`,
  `algebraicTraitNearbyModel`,
  `instAlgebraSubtypeSeparableClosureLaurentSeriesMemIntermediateFieldRatFuncEndFieldEndGenericClosureAlgebraicGenericClosure`,
  `instAlgebraSubtypeSeparableClosureLaurentSeriesMemIntermediateFieldRatFuncEndFieldEndGenericClosureEndUnramifiedFieldAlgebraicGenericClosure`,
  `instFieldAlgebraicGenericClosure` and `nearbyGenericFibreComparison`.
- `Langlands.Correspondence.Laumon.NearbySpecialization`: in `Langlands.Henniart.Laumon`,
  `chartNearbyCyclesCoefficientMap`, `chartSpecialization` and `nearbySpecialization`.
- `Langlands.Correspondence.Laumon.StrictTargetTrait`: in `Langlands.Henniart.Laumon`,
  `strictRingGalois`.
- `Langlands.Correspondence.Laumon.Traits`: in `Langlands.Henniart.Laumon`, `endField`,
  `endGenericClosure`, `endRing`, `endStrictRing`, `endStrictRingHom`, `endStrictTrait`,
  `endUnramifiedField` and `laurentSeriesRatFuncAlgebra`.
