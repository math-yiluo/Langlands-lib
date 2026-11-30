# Change of strictly henselian trait for vanishing cycles, finite coefficients: proof

Module `Langlands.Correspondence.Laumon.VanishingCyclesTraitChangeProof`. The theorem
`Langlands.Henniart.Laumon.vanishingCyclesTraitChange` proves
`Langlands.Henniart.Laumon.VanishingCyclesTraitChangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`) at its universe parameter `u`.

## The statement

The statement follows SGA 4½, *Th. finitude*, Proposition 3.7, p. 247, for the vanishing
cycles of the model `M_a = algebraicTraitNearbyModel ι f` of a chart `f : X ⟶ Spec A` with
`ι : A →+* R^nr`, `R^nr = endStrictRing k`. The total space of `M_a` is the strict chart
`X^nr = strictChart ι f`, its generic fibre lies over the algebraically closed field
`Ω_a = algebraicGenericClosure k`, and `algebraicChartVanishingTriangle Λ f K` is the chosen
distinguished triangle on its specialization map `algebraicChartSpecialization Λ f K`.

The coefficients are `Λ = Profinite.continuousMapRingObj T` for a finite discrete ring `T`,
with a prime `p` invertible in `T` that divides every natural number whose image in the residue
field of `R^nr` vanishes. In positive residue characteristic this forces `p` to be the residue
characteristic; in residue characteristic zero the divisibility condition holds for every
prime. Assume that `R^nr` is a strictly henselian discrete valuation ring and that
`X^nr ⟶ Spec R^nr` is locally of finite type, quasi-compact and separated. The data are:

- an injective local map `ι' : R^nr ⟶ R₂` to a strictly henselian discrete valuation ring, with
  `𝔪_{R₂} = ι'(𝔪_{R^nr}) R₂`;
- an algebraically closed field `Ω₂`, algebraic over `R₂` through an injective `a₂`, and
  `c : Ω_a ⟶ Ω₂` with `c ∘ (R^nr ⟶ K^nr ⟶ Ω_a) = a₂ ∘ ι'`;
- a separably closed field `κ` with `b₂ : R₂ ⟶ κ` of kernel `𝔪_{R₂}`;
- the model `selfNearbyModel j i` with total space `Z`, generic fibre `j : G ⟶ Z` and special
  fibre `i : Z' ⟶ Z`, a morphism of models `ψ` from it to `M_a` over `gt : Z ⟶ X^nr` and `gs`
  with `ψ.total = gt`, and a commutative square `sq` of `i`, `gs`, `gt` and the special fibre
  of `M_a`;
- cartesian squares: `j` over `Spec a₂`, `i` over `Spec b₂`, `gt` over `Spec ι'`, with
  compatible generic maps `ψ.generic` and `g₂`.

Then for every complex `K` on `X^nr` whose restriction to the generic fibre of `M_a` is bounded
below of étale origin, there is a morphism `θ` from the pullback along `gs` of
`algebraicChartVanishingTriangle Λ f K` to the chosen triangle on
`selfModelSpecialization Λ j i (L(gt)^* K)` whose first component is the comparison
`pullbackSquareComparison Λ sq` at `K`, whose second component is the pullback exchange of `ψ`
at `K`, and whose second and third components are invertible.

## The proof

### Specialization is the unit

`selfModelSpecialization_eq` and `algebraicChartSpecialization_eq`: on `selfNearbyModel j i`
and on `M_a` the specialization map at `K` is `Li^*(η_K)`, with `η` the unit of
`derivedUpperStarLowerStarAdjunction Λ j`, that is, of `Lj^* ⊣ Rj_*`. Both specialization maps
are by definition `twistSpecializationMap` at the isomorphism `e : Lε^* K ≅ Lj^* K` composed of
`leftDerivedUpperStarCompOfEq` for `j ≫ 𝟙 = ε` and `Lj^*` of `leftDerivedUpperStarId`, that is,
`Li^*(η_K ≫ Rj_*(e⁻¹))`. The weil-conjectures lemma
`leftDerivedUpperStarCompOfEq_hom_app_comp_map_leftDerivedUpperStarId_self` says that `e.hom`
is the identity, and the lemma `map_comp_map_inv_aux` (`I(u ≫ R(e⁻¹)) = I(u)` when
`e.hom = 𝟙`) concludes. On both models `ε` and `j` are definitionally equal.

### The square of specialization maps

The lemma `pullbackExchange_aux` is about arbitrary categories. Given adjunctions `Lj₂ ⊣ Rj₂`
and `Lj₁ ⊣ Rj₁`, functors `Lt`, `Lg`, `Li₂`, `Li₁`, `La'`, isomorphisms
`ψ : Li₂ ⋙ La' ≅ Lt ⋙ Li₁` and `θ : Lt ⋙ Lj₁ ≅ Lj₂ ⋙ Lg`, put `Ψₙ = Ljₙ ⋙ Rjₙ ⋙ Liₙ`,
`σₙ = Liₙ(ηₙ)` and

    α = (Lj₂ ⋙ Rj₂) ◁ ψ.hom ≫ (Lj₂ ◁ mate(θ.hom) ≫ θ⁻¹ ▷ Rj₁) ▷ Li₁.

Then `La'(σ₂ K) ≫ α_K = ψ_K ≫ σ₁(Lt K)`. The proof uses the naturality of `ψ.hom` at the unit
`η₂`, Mathlib's `unit_mateEquiv` and `θ.hom ≫ θ.inv = 𝟙`. This lemma and
`map_comp_map_inv_aux` are those of the same names in
`Langlands.Correspondence.Laumon.NearbySpecializationProof`, where they are private; the
module repeats them as private lemmas.

`algebraicChartSpecialization_pullbackExchange` applies it with the derived pullbacks and direct
images of `M_a` and `selfNearbyModel j i`, the comparison `pullbackSquareComparison Λ sq` as the
isomorphism called `ψ` in the lemma, `θ = pullbackSquareComparison Λ ⟨ψ.comm_j⟩` for the
morphism of models `ψ`, and `α = ψ.pullbackExchange Λ`, giving

    L(gs)^*(sp_a K) ≫ (ψ.pullbackExchange Λ)_K = (pullbackSquareComparison Λ sq)_K ≫ sp(L(gt)^* K).

As in `NearbySpecializationProof`, the third factor of the definition of
`ψ.pullbackExchange Λ` is the comparison of the square of the maps `ε`; since `ε = j` on both
models and `ψ.total = gt`, this square is the transpose of the square of the maps `j`, and
`pullbackSquareComparison_flip` identifies its comparison with the inverse of `θ`. The proof
destructures `ψ` and substitutes the hypothesis `ψ.total = gt`, and replaces the pullback
exchange and the comparison of `sq` by variables with `generalize`, so that matching the lemma
does not unfold the derived functors.

### The morphism of triangles

`exists_algebraicChartVanishingTriangle_hom`: the pullback along `gs` of the distinguished
triangle on `sp_a K` is distinguished (`Functor.map_distinguished`, for the triangulated functor
`L(gs)^*`), and so is the chosen triangle on `sp(L(gt)^* K)`
(`chosenCoconeTriangle_distinguished`). The square above is a morphism between their first
morphisms, and `complete_distinguished_triangle_morphism` completes it to a morphism `θ` of
triangles whose first two components are the comparison of `sq` and the pullback exchange of
`ψ`. Since the first component is an isomorphism, `isIso₃_of_isIso₁₂` gives that the third
component is invertible when the second is. `exists_algebraicChartVanishingTriangle_hom_of_isIso`
records the conclusion with both components invertible, under the hypothesis that the pullback
exchange is invertible at `K`. These lemmas, like the two of the preceding sections, hold for
every commutative condensed ring `Λ`; the invertibility of the pullback exchange, below, is
proved only for finite coefficients.

### Invertibility of the pullback exchange

`isIso_algebraicTraitNearbyModel_pullbackExchange` is stated for
`Λ = Profinite.continuousMapRingObj T` with `T` finite, the prime `p` as in the statement, and
complexes `K` whose restriction to the geometric generic fibre of `M_a` is bounded below of
étale origin. It applies weil-conjectures'
`AlgebraicGeometry.ProEtale.CondensedRing.isIso_pullbackExchange_app_of_isPullback_trait_finite`
with `N = M_a`, `M = selfNearbyModel j i`, `φ = ψ`, the trait `R₁ = R^nr` with structure map
`q₁ = strictChartStructure ι f`, the generic field `Ω₁ = Ω_a` with
`a₁ : R^nr ⟶ K^nr ⟶ Ω_a`, and `g₁` the second projection of the geometric generic fibre of
`M_a`. Its remaining hypotheses are those of the statement, except for:

- `Ω_a` is algebraically closed: it is `AlgebraicClosure` of the separable closure
  `endGenericClosure k` (`AlgebraicClosure.isAlgClosed`).
- `a₁` is injective (`injective_strictRing_algebraicGenericClosure`): it is the composite of the
  inclusion of `R^nr` into `K^nr` and a field map.
- `Ω_a` is algebraic over `R^nr` (`isAlgebraic_strictRing_algebraicGenericClosure`). It is
  algebraic over the end field `K = endField k` (the instance
  `isAlgebraic_endField_algebraicClosure` of `Langlands.Correspondence.Laumon.ClosurePowerMap`),
  hence over the end ring `R = endRing k`, of which `K` is the fraction field
  (`isFractionRing_endRing` of `Langlands.Correspondence.Laumon.EndProjectiveStalk` and
  `IsFractionRing.comap_isAlgebraic_iff`), and then over `R^nr` by
  `Algebra.IsAlgebraic.extendScalars` along the injective map `endStrictRingHom k : R ⟶ R^nr`.
- The generic square of `M_a` over `Spec a₁` is cartesian
  (`isPullback_algebraicTraitNearbyModel_j`): the generic map of `M_a` is the composite of the
  two first projections of the pullback of `strictChartGenericPoint ι f` along
  `Spec Ω_a ⟶ Spec K^nr` and of the pullback of `strictChartStructure ι f` along
  `strictTraitGenericPoint k`, and the two cartesian squares paste (`IsPullback.paste_horiz`).
- The square of `ψ.total` over `Spec ι'` is cartesian: it is the hypothesis on `gt`, rewritten
  by `ψ.total = gt`.

The instances `LocallyOfFiniteType`, `QuasiCompact` and `IsSeparated` of
`strictChartStructure ι f` are restated with the total space of `M_a` as source, which is
`X^nr` by definition.

### Assembly

`vanishingCyclesTraitChange` introduces the data of the statement and applies
`exists_algebraicChartVanishingTriangle_hom_finite`, the instance of
`exists_algebraicChartVanishingTriangle_hom_of_isIso` at
`Λ = Profinite.continuousMapRingObj T`, to the invertibility of the pullback exchange.

The type of `exists_algebraicChartVanishingTriangle_hom_of_isIso` at
`Λ = Profinite.continuousMapRingObj T` and the conclusion of the statement are the same
expression except for proofs nested in them, which Lean does not compare by itself without
unfolding the derived categories. Two differences occur.

- In `exists_algebraicChartVanishingTriangle_hom_finite`, whose statement copies the
  conclusion of `VanishingCyclesTraitChangeStatement`, the instances
  `MonObj (Profinite.continuousMapRingObj T)` contain proofs whose propositions are written with
  `Ab`, where the instances obtained by instantiating `Λ` in
  `exists_algebraicChartVanishingTriangle_hom_of_isIso` contain proofs of the same
  propositions written with `AddCommGrpCat`. The two categories are the same by
  definition (`Ab` is an abbreviation), but the propositions differ as expressions, which the
  Library tactic `exact_mod_proofs` (module `Langlands.Tactic.ExactModProofs`) does not accept.
  The module therefore defines the local tactic `exact_mod_closed_proofs`. It abstracts the
  differing closed proofs `r₁, …, rₙ` of the goal and `q₁, …, qₙ` of the type of the term into
  an auxiliary motive `M`, with the `i`-th hole of the type of `rᵢ`, and closes the goal with
  `Eq.mp (Eq.refl (M r₁ … rₙ)) e`. The kernel checks this cast by comparing `M r₁ … rₙ` with
  `M q₁ … qₙ` argument by argument, so it checks that the type of each `qᵢ` is definitionally
  equal to that of `rᵢ` and does not unfold the rest of the expression. The proof of
  `exists_algebraicChartVanishingTriangle_hom_finite` first reverts `K` and the hypothesis on
  `K`, and applies the tactic to `exists_algebraicChartVanishingTriangle_hom_of_isIso` before
  `K` is supplied: the type of `K` contains the instances, and applying the lemma to `K` would
  make the kernel compare that type with the binder type of the lemma in full.
- The statement carries the auxiliary theorems `…_proof_k` that Lean generated when it
  elaborated `Langlands.Correspondence.Laumon.VanishingCycles`, where the lemma carries the
  proofs as elaborated in this module. One of them, a proof of
  `HasSheafCompose (forget₂ RingCat Ab)`, has a beta-normal type in the statement, while the
  type of the proof elaborated here contains a beta-redex. After `beta_reduce` at the
  hypothesis, `exact_mod_proofs` closes the goal through a cast whose check compares only the
  differing proofs.

These steps concern how Lean compares the two expressions; the mathematics is that of the
preceding sections.

## Axioms

`#print axioms Langlands.Henniart.Laumon.vanishingCyclesTraitChange` lists only `propext`,
`Classical.choice` and `Quot.sound`.

## Imports

The module imports `Langlands.Correspondence.Laumon.VanishingCycles` (the statement),
`Langlands.Correspondence.Laumon.ClosurePowerMap` (algebraicity of `Ω_a` over the end field),
`Langlands.Correspondence.Laumon.EndProjectiveStalk` (the end field is the fraction field of the
end ring), `WeilConjectures.SixFunctors.NearbyCycles.TraitChangeFiniteCoefficient` (the
invertibility of the pullback exchange) and `Langlands.Tactic.ExactModProofs`. Like the
statement's module, it removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric` and makes `HasDerivedCategory.ofIsGrothendieckAbelian` a
local instance.
