# Continuity of the nearby and vanishing stalks

This module states the finiteness and continuity of the Galois action on the stalks of the
nearby and vanishing cycles of the strict charts. It covers the finite, integral and rational
coefficient levels. Its row in §4.4 of
`notes/henniart/laumon-local-fourier-weil-conjectures-design.md` is `NearbyCycleContinuity`, with
the statements `FiniteNearbyVanishingStalkActionStatement` and
`AdicNearbyVanishingStalkStatement`. The names are those of the design note. The module adds the
definitions `nearbyStalkCohomology`, `pointStalkComplex`, `pointStalkCohomology`,
`pointStalkAction`, `rationalPointStalkAction`, `IsDiscreteContinuousAction`,
`IsContinuousFiniteModelStalk` and `IsFiniteVanishingStalkContinuous`. The module states the two
statements and does not prove them. The section "Statements" names, for each, the
weil-conjectures theorems it specializes and what the argument adds to them.

## Notation

`k` is a finite field. `K' = endField k`, its separable closure `Ω_s = endGenericClosure k` and
the arithmetic Galois group `G = Gal(Ω_s/K')` with its Krull topology are those of the module
`Langlands.Correspondence.Laumon.Traits`. `R = endRing k` is the ring of the end trait,
`R^nr = endStrictRing k` its strict henselization with fraction field
`K^nr = endUnramifiedField k` and residue field `k̄ = strictResidueRing k`, and
`I = Gal(Ω_s/K^nr)` is the inertia subgroup of `G`. Take a chart `f : X ⟶ Spec (endRing k)` of
the end trait with `ι = endStrictRingHom k`, a rational special point `x₀ : Spec k ⟶ X` and its
lift `x = rationalStrictChartPoint x₀ hx₀` to the geometric special fibre of `X^nr`. These are
as in the module `Langlands.Correspondence.Laumon.NearbyCycles`. `G` preserves `ι`
(`strictRingGalois_comp_endStrictRingHom`) and fixes `x` up to the residue automorphism
(`rationalStrictChartPoint_galois`), so the whole of `G` acts on the stalks at `x`.

The vanishing cycles `Φ(B) = vanishingCycles Λ f B` are the chosen cone of the module
`Langlands.Correspondence.Laumon.VanishingCycles`. The maps on them are those of a structure
`S : VanishingCyclesMaps ι f` of that module. Its field `S.act Λ B σ hσ : L(s_σ)^* Φ(B) ⟶ Φ(B)`
is the arithmetic action, for all coefficient rings `Λ` and all complexes `B` at once, and
`S.IsSystem` states the compatibility of the maps of `S` with the triangles and with each
other.

## Definitions

The stalks of the nearby cycles are those of the Library. The stalk complex of `Ψ(B)` at a
point `x` is `arithmeticNearbyStalkComplex Λ B x` in `D(Γ Λ)`, and the action of `G` on it at the
lift of a rational point is `rationalNearbyStalkAction Λ B x₀ hx₀ σ`. Both are declared in
`Langlands.Correspondence.Laumon.NearbyCycles`, and the statements of this module use them
unchanged. The vanishing cycles `Φ(B)` are a chosen cone, and the Library has no stalk of a
general complex on the special fibre. The definitions `pointStalk*` below supply it. They repeat
the Library construction for a complex `C` and a family of maps `act` in place of `Ψ(B)` and
`nearbyCyclesAction`, and the statements apply them only to `C = Φ(B)` and `act = S.act Λ B`.

- `nearbyStalkCohomology Λ f B x n` is the `n`-th cohomology module
  (`DerivedCategory.homologyFunctor`) of `arithmeticNearbyStalkComplex Λ B x`.
- `pointStalkComplex Λ f C x` is the coefficient complex of the stalk of a complex `C` on the
  special fibre at a point `x`, in `D(Γ Λ)`. It is formed as the Library
  `arithmeticNearbyStalkComplex` is for `Ψ(B)`. It is the terminal sections
  (`condensedRingCoefficientSections`) of the direct image to `Spec ℤ` of `Lx^* C`.
  `pointStalkCohomology Λ f C x n` is its `n`-th cohomology module.
- `pointStalkAction Λ f C act x σ hσ τ hx` is the endomorphism of `pointStalkComplex Λ f C x`
  induced by maps `act σ : L(s_σ)^* C ⟶ C`, for a map `τ` of the point with
  `x ≫ s_σ = Spec τ ≫ x`. It repeats the construction of the Library
  `arithmeticNearbyStalkAction` from `nearbyCyclesAction`, through `arithmeticNearbyStalkMove`
  and `arithmeticNearbyStalkTransport`, with `C` and `act` in their place.
  `rationalPointStalkAction Λ C act x₀ hx₀ σ` is its value at the lift of a rational point with
  `τ` the residue automorphism of `σ`, as for the Library `rationalNearbyStalkAction`.
- `IsDiscreteContinuousAction ρ` is said of a family of endomorphisms `ρ g` of a module `M`,
  indexed by a topological space `G`. It says that every orbit map `g ↦ ρ g v` is continuous for
  the discrete topology of `M`: for all `v` and `w` in `M` the fibre `{g | ρ g v = w}` is open.
  The definition asks no law of the family, so it is the continuity of the map
  `G × M ⟶ M` for discrete `M` whatever the family is. When `G` is a topological group and `ρ`
  is an action, the nonempty fibres of the orbit map of `v` are the cosets of the stabilizer of
  `v`, so the property is then equivalent to the stabilizer of every element being open.
- `IsContinuousFiniteModelStalk ℓ M ρ` says that a `Γ ℚ̄_ℓ`-module `M` with endomorphisms `ρ g` is
  a continuous ℓ-adic representation defined over a finite extension of `ℚ_ℓ`. There is a
  finite-dimensional representation `V` of the group over `E = ℚ̄_ℓ` (`FiniteRepresentation`) that
  is `IsLadicContinuous` and `IsLadicDefinedOverFiniteExtension`. These are the notions of the
  module `Langlands.Correspondence.HenniartLadicClasses`, which (b1)–(b2) of the design note use.
  There is also an additive isomorphism `V ≃ M` that is semilinear for
  `Profinite.PadicAlgCl.constRingHom : ℚ̄_ℓ ⟶ Γ ℚ̄_ℓ` and intertwines the actions. This ring map is
  bijective: it is injective as a map from a field, and surjective by the weil-conjectures
  theorem `Profinite.PadicAlgCl.constRingHom_surjective`
  (`CategoryTheory.RingObjects.Condensed.PadicAlgClGlobalSections`).
- `IsFiniteVanishingStalkContinuous S` is said of `S : VanishingCyclesMaps (endStrictRingHom k) f`.
  Take a finite discrete ring `T` in which the characteristic of `k` is invertible, a bounded
  constructible complex `B` of sheaves of `T`-modules on `X`, a rational point `x₀` and an
  integer `n`. Then `Hⁿ(Φ(B)_x) = pointStalkCohomology … Φ(B) x n` is a finite set, and the
  family `σ ↦ Hⁿ(rationalPointStalkAction … Φ(B) (S.act … B) x₀ hx₀ σ)` indexed by `G` satisfies
  `IsDiscreteContinuousAction`.

The two families to which the statements apply `IsDiscreteContinuousAction` are actions of
`G`, by statements that the Library holds as statements. For the nearby stalk the unit and
composition laws `ρ(1) = 1` and `ρ(στ) = ρ(σ)ρ(τ)` of `rationalNearbyStalkAction` are the
statement `RationalNearbyStalkGaloisStatement` of `Langlands.Correspondence.Laumon.NearbyCycles`,
the first conjunct of `NearbyStalkGaloisStatement`. For the vanishing stalk, the property
`S.IsEquivariant`, a conjunct of `S.IsSystem`, gives `IsVanishingCyclesAction Λ f B (S.act Λ B)`,
whose second and third conjuncts are the unit and composition laws of the maps
`L(s_σ)^* Φ(B) ⟶ Φ(B)`. They pass to `rationalPointStalkAction` by the argument that derives
`RationalNearbyStalkGaloisStatement` from the same two laws of `nearbyCyclesAction`, since the
two stalk constructions are the same. This module does not state the laws for the vanishing
stalk. So for both families the property is the openness of all stabilizers, and the
definition does not depend on this.

## Statements

Both statements are for a finite field `k` and a chart `f : X ⟶ Spec (endRing k)` that is
locally of finite type and quasi-compact.

### The finite level

`FiniteNearbyVanishingStalkActionStatement` has two parts.

1. Take a finite discrete ring `T` in which the characteristic of `k` is invertible, a bounded
   constructible complex `B` of sheaves of `T`-modules on `X` (`boundedConstructible`), a
   rational point `x₀` and an integer `n`. Then the stalk cohomology
   `Hⁿ(Ψ(B)_x) = nearbyStalkCohomology … B x n` is a finite set, and the family
   `σ ↦ Hⁿ(rationalNearbyStalkAction … B x₀ hx₀ σ)` indexed by `G` satisfies
   `IsDiscreteContinuousAction`.
2. There is `S : VanishingCyclesMaps (endStrictRingHom k) f` with `S.IsSystem` and
   `IsFiniteVanishingStalkContinuous S`. So one compatible system of maps on the chosen cones,
   the same for all finite coefficient rings and all inputs, has finite stalks with continuous
   orbit maps.

This is the continuity of the action of SGA 7 XIII, 1.3.2 (1.3.2.2), p. 94, on the stalks of
the derived functors of 2.1.1, pp. 98–99, for the whole Galois group of the target. Those are
formed for bounded below étale complexes with torsion prime to the residue characteristic, the
setting of the finite level here. Finiteness is the constructibility of SGA 4½, *Th. finitude*,
Théorème 3.2, p. 244, under the coefficient convention of p. 233 (a noetherian ring killed by an
integer invertible on the base), with Proposition 3.7, p. 247, for the surjective morphism of
strictly local traits from the standard complete trait. For `Φ` it follows from the triangle
(1.4.2.2), pp. 97–98.

Continuity on `Φ` is asserted of a system that exists, and not of every system. In SGA 7 the
cone is functorial and carries its action. Here `Φ(B)` is a chosen cone, and two families of
maps on it that are compatible with the triangle and satisfy the action laws can differ by a
cocycle of `G` with values in maps between the cohomology of the outer vertices. The axioms of
a triangulated category do not force such a cocycle to be continuous.

The statement specializes the following weil-conjectures theorems. Their names are given in
the namespace `AlgebraicGeometry.ProEtale.CondensedRing` unless another namespace is written,
and their modules are listed under "External declarations". `M_s = traitNearbyModel ι f` is the
model of the chart with geometric generic field `Ω_s`, and
`M_a = algebraicTraitNearbyModel ι f` the model with an algebraic closure `Ω_a` of `Ω_s`
(`Langlands.Correspondence.Laumon.NearbyGenericFibre`). Both have source and total space
`X^nr`, so their nearby cycles are `Li^* Rj_* Lj^*`.

- *Generic-fibre exchange.* `Ψ_s ≅ Ψ_a` is the Library statement
  `NearbyGenericFibreComparisonStatement`. It specializes
  `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isUniversalHomeomorphism_generic`. That
  theorem is for two models with the same source, total space and special fibre whose geometric
  generic fibres are related by a universal homeomorphism `g` with `j_a = g ≫ j_s` and
  `ε_a = g ≫ ε_s`. It holds for every condensed commutative coefficient ring and every input.
- *Change of trait.* `isIso_pullbackExchange_app_of_isPullback_trait_finite` is the form of
  Proposition 3.7 used. Its scope is as follows. The coefficient ring `T` is finite discrete,
  and a prime `p` that divides every integer vanishing in the residue field of `R₁` is a unit
  in `T`. `R₁ ⟶ R₂` is an injective local
  map of strictly henselian discrete valuation rings that is unramified (the maximal ideal of
  `R₂` is generated by that of `R₁`). `Ω₁` and `Ω₂` are algebraically closed fields containing
  `R₁` and `R₂` and algebraic over them, with a compatible map `Ω₁ ⟶ Ω₂`. The total space of the
  model `N` over `R₁` is separated, locally of finite type and quasi-compact over `R₁`, with
  cartesian generic square. The model `M` over `R₂` has cartesian generic, special and total
  squares. The input is a complex whose restriction to the geometric generic fibre of `N` is
  bounded below of étale origin (`AlgebraicGeometry.ProEtale.DerivedCategory.plusEtaleOrigin`
  after `AlgebraicGeometry.ProEtale.finiteCoefficientDerivedEquivalence`). The conclusion is that the pullback exchange
  `Lf'^* Ψ_N(B) ⟶ Ψ_M(Lf^* B)` is invertible. It is applied with `R₁ = R^nr`, `Ω₁ = Ω_a`, and
  `R₂ = k̄[[t']]` the completion of `R^nr`, the ring of the standard complete trait
  `AlgebraicGeometry.trait k̄`. The two traits have the same residue field `k̄`, so the special
  fibres agree.
- *Reaching the scope locally.* The chart `X^nr` is locally of finite type and quasi-compact
  over `R^nr`, and need not be separated. Cover it by finitely many affine opens `V`, which are
  separated. `NearbyCyclesModel.isIso_pullbackExchange_restrictHom` says that the nearby cycles
  `Li^* Rj_* Lj^*` commute with restriction to an open of the total space
  (`NearbyCyclesModel.restrict`, `NearbyCyclesModel.restrictHom`), for every coefficient ring.
  The étale origin of the generic restriction of a bounded constructible input comes from
  `boundedConstructible_iff_of_finite`, which identifies bounded constructibility over a finite
  discrete ring with that of the corresponding étale complex.
- *Finiteness.* `NearbyCyclesModel.boundedConstructible_geometricNearbyCycles_obj_of_finite` is
  the form of Théorème 3.2 used. Its scope is a model with `NearbyCyclesModel.IsTraitModel`: the
  total space is separated, locally of finite type and quasi-compact over `Spec k'[[t]]` for a
  separably closed field `k'`, and `j` and `i` are the base changes of the geometric generic
  point and the closed point. `T` is finite discrete, and a prime `p` that divides every integer vanishing in `k'` is a unit
  in `T`. For a bounded
  constructible input on the total space, the geometric nearby cycles
  `(NearbyCyclesModel.geometric M).nearbyCycles`, which are `Li^* Rj_* Lj^*`, are bounded
  constructible on the special fibre. Applied to the base change of each `V` to `k̄[[t']]` and
  carried back by the two exchanges, it gives that `Ψ(B)` is bounded constructible on the
  special fibre of `X^nr`. Its pullback to the point `x` is bounded constructible by
  `boundedConstructible_leftDerivedUpperStar_obj_of_scheme`. The modules on the separably closed
  point `Spec k̄` are the condensed modules, by
  `AlgebraicGeometry.ProEtale.isEquivalence_mapMod_upperStarFromPoint`, and there the sections
  are the evaluation at the one-point set, which is exact. So the cohomology of the stalk
  complex of a bounded constructible complex of `T`-modules is finite. This last step is part of
  the argument and is not a single theorem of weil-conjectures. For `Φ(B)` finiteness follows
  from that of the stalks of `Li^* B^nr` and `Ψ(B)` by the long exact sequence of the triangle.
- *Inertia.* `NearbyCyclesModel.exists_forall_homology_galoisLayerAction_eq_id_of_isGenerated`
  is a result about the inertia subgroup only. Its scope is a model `N` with quasi-compact and
  quasi-separated `j`, a Galois extension `Ω` of the generic field `L` of `N`, the model
  `NearbyCyclesModel.galoisLayer` with generic field `Ω` over the same special fibre, a finite
  discrete coefficient ring, and an input whose generic restriction is bounded below of étale
  origin. If the cohomology sheaf `H^q(Ψ(C))` is generated by finitely many finitely presentable
  objects (`CategoryTheory.IsGeneratedByFinitelyPresentable`), then there is a finite Galois
  extension `L'` of `L` in `Ω` such that every element of `Gal(Ω/L)` fixing `L'` acts as the
  identity on `H^q(Ψ(C))` through `NearbyCyclesModel.galoisLayerAction`. It is applied to
  `N = strictChartModel ι f`, `L = K^nr` and `Ω = Ω_s`. The generation hypothesis comes from
  `isGeneratedByFinitelyPresentable_homology_of_boundedConstructible`, for bounded
  constructible complexes on a quasi-compact quasi-separated scheme. The action of
  `galoisLayerAction` is that of `nearbyCyclesAction` on `I`, by the fourth conjunct of the
  second part of the Library statement `NearbyStalkGaloisStatement`. The pullback of module
  objects is exact (`preservesFiniteLimits_upperStar`), so `Hⁿ` of the stalk complex at `x` is
  the stalk of the cohomology sheaf, and an open subgroup of `I` acts trivially on
  `Hⁿ(Ψ(B)_x)`.
- *The whole group.* The passage from `I` to `G` is not in weil-conjectures, whose action fixes
  the special fibre. It uses the action laws and the finiteness. The kernel `I₀` of the action
  of `I` on the finite stalk is open in `I` and normal in `G`. Choose an open normal subgroup
  `U` of `G` with `U ∩ I ⊆ I₀`. The action of `U` factors through `U/(U ∩ I)`, an open subgroup
  of `G/I = Gal(k̄/k)`, which is procyclic by the Library theorem
  `Langlands.Galois.FiniteField.profiniteEquivalence`
  (`Langlands.Galois.FiniteField.ComparisonProof`). A homomorphism from an open subgroup `A` of
  a procyclic group to a finite group kills `eA` for `e` the exponent of its image, and `eA` is
  open in `A`. So the kernel of the action on the stalk is open in `G`. A subgroup of finite
  index of `G` need not be open, so the finiteness of the stalk alone does not give this.
- *Vanishing cycles.* For each finite Galois extension `L'` of `K^nr` in `Ω_s` the chart has a
  model with generic field `L'`, with its specialization map and cone.
  `NearbyCyclesModel.nonempty_isColimit_homology_nearbyCycles_galoisTower` says that, for a
  finite discrete coefficient ring, quasi-compact quasi-separated `j` and a bounded below
  complex on the generic fibre whose terms are of étale origin, the cohomology sheaves of
  `Li^* Rj_*` at the geometric layer are the filtered colimit of those at the finite layers.
  With a cone that is functorial in the specialization map, exactness of filtered colimits
  then identifies the cohomology of the geometric cone with the colimit of the cohomology of
  the finite-layer cones. The image of the layer `L'` is fixed by the open subgroup
  `Gal(Ω_s/L')` of `I`, and the finite stalk is the image of one layer. The system `S` is
  obtained by transporting the maps of a functorial cone along isomorphisms with the chosen
  cones, as described in the page of `Langlands.Correspondence.Laumon.VanishingCycles`. So the
  action of `S.act` on the stalk is conjugate to the functorial one, an open subgroup of `I`
  acts trivially on it, and the passage to `G` is as for `Ψ`.

### The integral and rational levels

`AdicNearbyVanishingStalkStatement` has two parts.

1. Take a prime `ℓ` different from the characteristic of `k` and a rational point `x₀`.
   - Integral level. For a finite extension `L` of `ℚ_ℓ` in `ℚ̄_ℓ` and a complex `B` with
     `𝒪_L`-coefficients that is derived complete (`derivedCompleteIntegers`) and bounded
     constructible, every `Hⁿ(Ψ(B)_x)` is a finitely generated `Γ 𝒪_L`-module, and so is every
     `Hⁿ(Φ(B)_x)`. No action enters this clause.
   - Rational level for `Ψ`. For a bounded constructible complex `K` with `ℚ̄_ℓ`-coefficients,
     every `Hⁿ(Ψ(K)_x)`, with the family `σ ↦ Hⁿ(rationalNearbyStalkAction … K x₀ hx₀ σ)`,
     satisfies `IsContinuousFiniteModelStalk`.
2. There is `S : VanishingCyclesMaps (endStrictRingHom k) f` with `S.IsSystem` and
   `IsFiniteVanishingStalkContinuous S` such that, for every prime `ℓ` different from the
   characteristic of `k`, every rational point `x₀`, every bounded constructible complex `K`
   with `ℚ̄_ℓ`-coefficients and every `n`, the module `Hⁿ(Φ(K)_x)` with the family
   `σ ↦ Hⁿ(rationalPointStalkAction … Φ(K) (S.act … K) x₀ hx₀ σ)` satisfies
   `IsContinuousFiniteModelStalk`. The system is the same for all `ℓ`, and it is also
   continuous at the finite levels.

In both parts the cohomology of the nearby stalk is `nearbyStalkCohomology` and that of the
vanishing stalk is `pointStalkCohomology`, as at the finite level.

In Laumon (2.4.2.2)–(2.4.2.3), p. 163, the local Fourier transforms are the ℚ̄_ℓ-vanishing
cycles `R¹Φ` at a point of `t ×_k η'`, as representations of the Galois group. The statement
gives these stalks the continuity and finite-model properties that representations of the
target Galois group must have. The classical sources state the finiteness for torsion
coefficients. The integral and rational levels are derived from the finite level in the
pro-étale formalism, by the following weil-conjectures theorems. Names in the namespace
`AlgebraicGeometry.ProEtale` are written `ProEtale.…` and the others are in
`AlgebraicGeometry.ProEtale.CondensedRing`.

- *Derived completeness.* `Ψ(B) = Li^* Rj_* Lε^* Lp^* B` is derived complete by
  `ProEtale.derivedCompleteIntegers_leftDerivedUpperStar_obj` (pullback between quasi-compact
  quasi-separated schemes) and `ProEtale.derivedCompleteIntegers_rightDerivedLowerStar_obj`
  (direct image along any morphism). `Φ(B)` is derived complete by
  `ProEtale.derivedCompleteIntegers_ext₂` (a distinguished triangle with derived complete
  outer vertices) applied to the rotated triangle.
- *Reduction.* The reduction of `Ψ(B)` modulo `ℓⁿ` is `Ψ` of the reduction of `B`. For `Rj_*`
  this is `isIso_derivedLowerStarIntegersModPowReduction`, which holds for every morphism of
  schemes and every complex. For the residue field `𝔽_L` the comparison
  `derivedUpperStarExtendScalarsPushHom` is invertible on bounded below complexes by
  `isIso_derivedUpperStarExtendScalarsPushHom_residueField_app`. The pullbacks commute with
  every change of coefficients by `derivedUpperStarExtendScalarsIso`. The Library statement
  `NearbyCyclesReductionStatement` (`Langlands.Correspondence.Laumon.NearbyCycleCoefficients`)
  is the form of both reductions for `Ψ`.
- *Integral constructibility.* The reduction of `B` to `𝔽_L` is bounded constructible by
  `ProEtale.boundedConstructible_derivedExtendScalars_residueField`. So the reductions of `Ψ(B)`
  and `Φ(B)` to `𝔽_L` are bounded constructible, by the finite level and the triangle. The
  criterion `ProEtale.boundedConstructible_of_derivedCompleteIntegers_of_residueField` (on a
  noetherian scheme, a derived complete `𝒪_L`-complex with bounded constructible reduction to
  `𝔽_L` is bounded constructible) applies on the special fibre, which is of finite type over
  `k̄`. It gives that `Ψ(B)` and `Φ(B)` are bounded constructible.
- *The integral stalk.* The pullback to `x` keeps derived completeness and bounded
  constructibility, and the point is treated through
  `ProEtale.isEquivalence_mapMod_upperStarFromPoint`.
  `ProEtale.isHomotopyLimit_canonicalReductionTowerCone` says that a derived complete
  `𝒪_L`-complex is the homotopy limit of its reductions modulo `ℓⁿ` with the canonical
  transitions (`ProEtale.canonicalReductionTowerCone`). The cohomology groups of the
  reductions are finite by the finite level, so their towers satisfy the Mittag-Leffler
  condition and `Hⁿ` of the integral stalk is their inverse limit. Lifting generators of its
  quotient by a uniformizer and approximating successively gives finite generation over `𝒪_L`.
  This last step is part of the argument and is not a theorem of weil-conjectures.
- *Integral models.* `X` is locally of finite type and quasi-compact over the discrete
  valuation ring `endRing k`, so it is noetherian.
  `exists_derivedCompleteIntegers_iso_integralModel` says that, on a noetherian scheme, a
  bounded constructible `ℚ̄_ℓ`-complex `K` is isomorphic to `ℚ̄_ℓ ⊗ (L ⊗ K₀)` for a finite `L` and
  a derived complete, bounded below, bounded constructible `𝒪_L`-complex `K₀`. It is an
  existence theorem for objects, with no functoriality. The Library statement
  `NearbyCyclesIntegralModelStatement` is its form for finite diagrams of complexes.
- *Rationalization.* `NearbyCyclesModel.nearbyCyclesExtendScalarsIso` gives
  `Λ' ⊗ Ψ^Λ(K) ≅ Ψ^{Λ'}(Λ' ⊗ K)` for a change of coefficients `Λ ⟶ Λ'`. Its hypothesis is a
  supplied comparison `φ` between `Rj_*` followed by scalar extension and scalar extension
  followed by `Rj_*`, for the generic inclusion `j` of the model, that is invertible at the
  geometric generic restriction `Lε^* K`. For `𝒪_L ⟶ L` and `L ⟶ ℚ̄_ℓ` the comparison is
  `derivedPushHom`, and it is invertible on bounded below complexes along a quasi-compact
  quasi-separated morphism, by `isIso_derivedPushHom_app_padicIntegers_of_isGE` and
  `isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`. The generic inclusion of
  the chart is quasi-compact and quasi-separated, as a base change of `Spec Ω_s ⟶ Spec R^nr`.
  The Library form is `NearbyCyclesRationalizationStatement`, written with
  `derivedUpperStarExtendScalarsPushHom`, the same canonical comparison.
- *The rational stalk.* At the point, `derivedUpperStarExtendScalarsIso` commutes `Lx^*` with
  the scalar extensions. `L` is flat over `𝒪_L` and `ℚ̄_ℓ` is flat over `L`, so
  `Hⁿ(Ψ(K)_x) ≅ ℚ̄_ℓ ⊗_{𝒪_L} Hⁿ(Ψ(K₀)_x)`, and likewise for `Φ`. The action of `G` on `Ψ(B)` is
  natural in `B` (a conjunct of `NearbyStalkGaloisStatement`) and commutes with the coefficient
  comparisons (the action conjuncts of `NearbyCyclesCoefficientNaturalityStatement`). For `Φ`
  the same holds for `S.act` by `S.IsEquivariant` and `S.IsCoefficientCompatible`. So the
  isomorphism is equivariant, with `G` acting on the right through the second factor. The
  image of `Hⁿ(Ψ(K₀)_x)` is then a `G`-stable lattice. The action on it is continuous for the
  `ℓ`-adic topology as an inverse limit of the actions at the levels `𝒪_L/ℓⁿ`, which are
  continuous by the finite level, for `Φ` by `IsFiniteVanishingStalkContinuous S`. This gives
  `IsLadicContinuous`. In a basis of the lattice the matrices have entries in `L`, which gives
  `IsLadicDefinedOverFiniteExtension`.

## External declarations

The weil-conjectures commit is `a25955cde4f85f67bef3149a6efc3efe20c22132`. There `#print axioms`
reports `[propext, Classical.choice, Quot.sound]` for every definition and statement of this
module except `IsDiscreteContinuousAction`, which reports `[propext, Quot.sound]`. It reports
`[propext, Classical.choice, Quot.sound]` for every external declaration named in this page,
with four exceptions that depend on no axioms: the weil-conjectures definition
`CategoryTheory.MonObj.Γ`, and Mathlib's `IsOpen`, `CategoryTheory.eqToHom` and
`CategoryTheory.Mod`. The main operations are the following.

- The stalk complex `pointStalkComplex` is formed with
  `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingCoefficientSections`
  (`SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology`) on
  `AlgebraicGeometry.ProEtale.specZ`, and with the structure map
  `AlgebraicGeometry.ProEtale.toSpecZ` and its compatibility
  `AlgebraicGeometry.ProEtale.comp_toSpecZ` (`SixFunctors.ProEtale.ModuleObject.Basic`). Its
  cohomology is taken with Mathlib's `DerivedCategory.homologyFunctor`
  (`Mathlib.Algebra.Homology.DerivedCategory.HomologySequence`).
- The derived pullback written `L((g)^*⟦Λ⟧)` is the total left derived functor
  `CategoryTheory.Functor.leftDerivedFunctor`
  (`CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs`, scoped notation `L(F)`) of the
  pullback of module objects `AlgebraicGeometry.ProEtale.CondensedRing.upperStar`
  (`SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs`, scoped notation `(g)^*⟦Λ⟧`). The
  derived direct image written `R((g)_*⟦Λ⟧)` is `CategoryTheory.Functor.rightDerivedFunctor`
  (`CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs`, scoped notation `R(F)`) of
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` (scoped notation `(g)_*⟦Λ⟧`, in the module
  of `upperStar`). The same `rightDerivedFunctor` derives the sections functor.
- `pointStalkAction` uses, in the namespace `AlgebraicGeometry.ProEtale.CondensedRing`, the
  adjunction `derivedUpperStarLowerStarAdjunction` and the composition isomorphism
  `leftDerivedUpperStarComp` (`SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`) and
  `leftDerivedUpperStarCompOfEq` (`SixFunctors.NearbyCycles.HomComp`), and Mathlib's
  `CategoryTheory.eqToHom`.
- The derived categories are those of the local instance
  `HasDerivedCategory.ofIsGrothendieckAbelian`
  (`CategoryTheory.GrothendieckAbelian.HasDerivedCategory`), installed with priority 20000 by the
  `attribute [local instance 20000]` line. The `attribute [-instance]` line removes the monoidal
  instances `CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric`
  (`CategoryTheory.ProEtaleCoefficients.RegularScalarExtensionMultiplication`) from instance
  search in this file, as in the Library module `Langlands.Correspondence.Laumon.NearbyCycles`.
- The coefficients: `AlgebraicGeometry.ProEtale.condensedRingObj`
  (`SixFunctors.ProEtale.ModuleObject.Basic`), the finite coefficient ring
  `Profinite.continuousMapRingObj` (`CategoryTheory.RingObjects.Condensed.ContinuousMap`), and
  `Profinite.padicIntegersRingObj` and `Profinite.padicAlgClRingObj`
  (`CategoryTheory.RingObjects.Condensed.EllAdic`), with the finite subextensions
  `PadicAlgCl.FiniteIntermediateField` (`CategoryTheory.RingObjects.EllAdic`) of Mathlib's
  `PadicAlgCl`. The global sections of a ring object are `CategoryTheory.MonObj.Γ`, declared in
  the weil-conjectures module `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv`, and the
  scalars `ℚ̄_ℓ ⟶ Γ ℚ̄_ℓ` are `Profinite.PadicAlgCl.constRingHom`
  (`CategoryTheory.RingObjects.GlobalSections`). The theorem
  `Profinite.PadicAlgCl.constRingHom_surjective`
  (`CategoryTheory.RingObjects.Condensed.PadicAlgClGlobalSections`) is cited under
  `IsContinuousFiniteModelStalk` and is used by no declaration of this module. The coefficient categories are built from
  Mathlib's `AlgebraicGeometry.Scheme.ProEt.topology` and `CategoryTheory.Mod`.
- The hypotheses on the input are `AlgebraicGeometry.ProEtale.boundedConstructible`
  (`ConstructibleSheaf.ProEtaleModule.DerivedCategory`) and
  `AlgebraicGeometry.ProEtale.derivedCompleteIntegers`
  (`SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic`).
- From Mathlib also: the Krull topology `krullTopology` on `Gal(Ω_s/K')`
  (`Mathlib.FieldTheory.KrullTopology`), `IsOpen` and `Module.Finite`.

The section "Statements" cites the following declarations for the theorems that the two
statements specialize. No declaration of this module uses them. The weil-conjectures module
names are given without their prefix `WeilConjectures`.

- For the finite level, in `AlgebraicGeometry.ProEtale.CondensedRing`:
  `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isUniversalHomeomorphism_generic`
  (`SixFunctors.NearbyCycles.UniversalHomeomorphismExchange`),
  `isIso_pullbackExchange_app_of_isPullback_trait_finite`
  (`SixFunctors.NearbyCycles.TraitChangeFiniteCoefficient`),
  `NearbyCyclesModel.isIso_pullbackExchange_restrictHom`, `NearbyCyclesModel.restrict`,
  `NearbyCyclesModel.restrictHom` and `NearbyCyclesModel.geometric`
  (`TraceFormula.Specialization.TraitModelRestrict`), `NearbyCyclesModel.IsTraitModel`
  (`TraceFormula.Specialization.TraitModel`),
  `NearbyCyclesModel.boundedConstructible_geometricNearbyCycles_obj_of_finite`
  (`TraceFormula.Specialization.NearbyFinitenessTorsionModels`),
  `boundedConstructible_iff_of_finite`
  (`SixFunctors.ProEtale.ModuleObject.FiniteComparison.BoundedConstructibleFinite`),
  `boundedConstructible_leftDerivedUpperStar_obj_of_scheme`
  (`SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar`),
  `preservesFiniteLimits_upperStar` (`SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs`),
  `NearbyCyclesModel.exists_forall_homology_galoisLayerAction_eq_id_of_isGenerated`
  (`SixFunctors.NearbyCycles.GaloisContinuityGenerated`), `NearbyCyclesModel.galoisLayer`
  (`SixFunctors.NearbyCycles.GaloisLayer`), `NearbyCyclesModel.galoisLayerAction`
  (`SixFunctors.NearbyCycles.GaloisAction`),
  `isGeneratedByFinitelyPresentable_homology_of_boundedConstructible`
  (`SixFunctors.ProEtale.ModuleObject.FiniteComparison.ConstructibleGenerated`) and
  `NearbyCyclesModel.nonempty_isColimit_homology_nearbyCycles_galoisTower`
  (`SixFunctors.NearbyCycles.GaloisContinuity`).
- For the finite level, elsewhere: `AlgebraicGeometry.trait`
  (`TraceFormula.Specialization.Trait`), `AlgebraicGeometry.ProEtale.DerivedCategory.plusEtaleOrigin`
  (`SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison`),
  `AlgebraicGeometry.ProEtale.finiteCoefficientDerivedEquivalence`
  (`SixFunctors.ProEtale.ModuleObject.FiniteComparison.Derived`),
  `CategoryTheory.IsGeneratedByFinitelyPresentable`
  (`Mathlib.CategoryTheory.Presentable.Finite`),
  `AlgebraicGeometry.ProEtale.isEquivalence_mapMod_upperStarFromPoint`
  (`SixFunctors.ProEtale.ModuleObject.SepClosedPoint`), and the Library theorem
  `Langlands.Galois.FiniteField.profiniteEquivalence`
  (`Langlands.Galois.FiniteField.ComparisonProof`).
- For the integral and rational levels, in `AlgebraicGeometry.ProEtale`:
  `derivedCompleteIntegers_leftDerivedUpperStar_obj`,
  `derivedCompleteIntegers_rightDerivedLowerStar_obj` and `derivedCompleteIntegers_ext₂`
  (`SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic`),
  `boundedConstructible_derivedExtendScalars_residueField`
  (`SixFunctors.ProEtale.ModuleObject.ReductionConstructible`),
  `boundedConstructible_of_derivedCompleteIntegers_of_residueField`
  (`SixFunctors.ProEtale.ModuleObject.DerivedComplete.IntegralCriterionResidue`),
  `isHomotopyLimit_canonicalReductionTowerCone` and `canonicalReductionTowerCone`
  (`SixFunctors.ProEtale.ModuleObject.DerivedComplete.LiftMorphisms`).
- For the integral and rational levels, in `AlgebraicGeometry.ProEtale.CondensedRing`:
  `isIso_derivedLowerStarIntegersModPowReduction`
  (`SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullCompatible`),
  `derivedUpperStarExtendScalarsPushHom` (`SixFunctors.ProEtale.ModuleObject.NonFlatPullCube`),
  `isIso_derivedUpperStarExtendScalarsPushHom_residueField_app`
  (`SixFunctors.ProEtale.ModuleObject.PushResidueFinal`), `derivedUpperStarExtendScalarsIso`
  (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPull`),
  `exists_derivedCompleteIntegers_iso_integralModel`
  (`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.IntegralModelAmbient`),
  `NearbyCyclesModel.nearbyCyclesExtendScalarsIso` (`SixFunctors.NearbyCycles.ExtendScalars`),
  `derivedPushHom` (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients`),
  `isIso_derivedPushHom_app_padicIntegers_of_isGE`
  (`SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso`) and
  `isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`
  (`SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite`).

The following list gives every weil-conjectures constant that occurs in the elaborated types
and values of the declarations of this module, the proof terms inside the definitions included.
The constants are listed by the weil-conjectures module that declares them, and the module
names are given without their prefix `WeilConjectures`. Besides the operations above, these are
the instances that instance search selects (sheaf and module-object categories, their monoidal,
abelian and Grothendieck abelian structures, sheafification and resolutions) and auxiliary
proof terms `_proof_n`. Each of them reports `[propext, Classical.choice, Quot.sound]`, except
`CategoryTheory.MonObj.Γ`, which depends on no axioms.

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
  `AlgebraicGeometry.ProEtale.QuotientChange`, `Modules` with `_proof_1` and `_proof_2`.
- `AlgebraicGeometry.InternalSectionTotalComparison`: in
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison`, `coefficientMonoid`.
- `AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness`: in `AlgebraicGeometry.Scheme`,
  `proEtaleSiteSmall` (private).
- `AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence`: in
  `AlgebraicGeometry.ProEtale.QuotientChange`, `module_tensor_four` (private), `module_tensor_left`
  (private) and `module_tensor_right` (private).
- `AlgebraicGeometry.SectionRepresentativeTensorArrow`: in
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison`, `compactInternalDerivedCategory`.
- `CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs`: in `CategoryTheory.Functor`,
  `PreservesKFlatQuasiIso` and `leftDerivedFunctor`.
- `CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs`: in `CategoryTheory.Functor`,
  `rightDerivedFunctor`.
- `CategoryTheory.GrothendieckAbelian.HasDerivedCategory`: in `HasDerivedCategory`,
  `ofIsGrothendieckAbelian`.
- `CategoryTheory.GrothendieckAbelian.HasSheafify`: in `CategoryTheory.GrothendieckTopology`,
  `hasSheafify_of_essentiallySmall` and `hasSheafify_proEtTopology`.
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
- `CategoryTheory.ModuleObjects.DerivedExtendScalars`: in `CategoryTheory.Mod`,
  `hasExactColimitsOfShape_int`.
- `CategoryTheory.ModuleObjects.GrothendieckAbelian`: in `CategoryTheory.Mod`,
  `hasFunctorialFlatResolution`, `instIsGrothendieckAbelian_weilConjectures` and `monoidalClosed`.
- `CategoryTheory.ModuleObjects.Monoidal`: in `CategoryTheory.Mod`,
  `instMonoidalPreadditive_weilConjectures` and `monoidalCategory`.
- `CategoryTheory.ModuleObjects.RegularEnd`: in `CategoryTheory.Mod`, `regularEndRingHom`.
- `CategoryTheory.ModuleObjects.Symmetric`: in `CategoryTheory.Mod`, `braidedCategory`.
- `CategoryTheory.Monoidal.Mod.Abelian`: in `CategoryTheory.Mod`, `instAbelian` and
  `instPreadditive`.
- `CategoryTheory.Monoidal.Mod.Limits`: in `CategoryTheory.Mod`,
  `instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`.
- `CategoryTheory.RingObjects.Ab`: in `AddCommGrpCat`, `monoidalCategory`, `monoidalClosed`,
  `monoidalPreadditive` and `symmetricCategory`.
- `CategoryTheory.RingObjects.Condensed.ContinuousMap`: in `Profinite`, `continuousMapRingObj` with
  `_proof_1`, `continuousMapRingSheaf` with `_proof_1` and `isCommMonObj_continuousMapRingObj`.
- `CategoryTheory.RingObjects.Condensed.EllAdic`: in `Profinite`, `isCommMonObj_padicAlgClRingObj`,
  `isCommMonObj_padicIntegersRingObj`, `padicAlgClCondensedRing`, `padicAlgClRingObj`,
  `padicIntegersCondensedRing` and `padicIntegersRingObj` with `_proof_1` and `_proof_2`.
- `CategoryTheory.RingObjects.EllAdic`: in `PadicAlgCl`, `FiniteIntermediateField` and
  `finiteIntermediateFieldValued._proof_7`.
- `CategoryTheory.RingObjects.GlobalSections`: in `Profinite`, `PadicAlgCl.constRingHom`.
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
- `Mathlib.CategoryTheory.Monoidal.Conv`: in `CategoryTheory.MonObj`, `Γ`, `Γ.instCommRing`,
  `Γ.instMonoid` and `Γ.instRing`.
- `Mathlib.CategoryTheory.Sites.Monoidal`: in `CategoryTheory.Sheaf`, `monoidalPreadditive`.
- `SixFunctors.NearbyCycles.HomComp`: in `AlgebraicGeometry.ProEtale.CondensedRing`,
  `leftDerivedUpperStarCompOfEq`.
- `SixFunctors.ProEtale.ModuleObject.Basic`: in `AddCommGrpCat`, `hasFunctorialFlatResolution`; in
  `AlgebraicGeometry.ProEtale`, `comp_toSpecZ`, `condensedRingObj`, `isCommMonObj_condensedRingObj`,
  `laxBraided_upperStarFromPoint`, `specZ`, `toSpecZ`, `upperStarFromPoint` and
  `pointLowerStar._proof_1`.
- `SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `condensedRingCoefficientSections` and
  `condensedRingScalarSections` with `_proof_2` and `_proof_3` and `_proof_6` and `_proof_9`.
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `modulesFlat` (private).
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration`: in the root
  namespace, `essentiallySmallSelfInstance` (private).
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange`: in the root namespace,
  `finiteProperCache11` and `finiteProperCache9`.
- `SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `derivedUpperStarLowerStarAdjunction`,
  `leftDerivedUpperStarComp`, `preservesKFlatQuasiIso_upperStar` and `cachedCoequalizers` (private).
- `SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic`: in `AlgebraicGeometry.ProEtale`,
  `derivedCompleteIntegers`.
- `SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `lowerStar`, `lowerStar_additive`, `upperStar` and
  `upperStar_additive`.

The following list gives every Library constant that occurs in the same types and values, by
the Library module that declares it. The auxiliary proof terms `_proof_n` of these Library
declarations also occur and are not listed. Each listed constant reports
`[propext, Classical.choice, Quot.sound]`.

- `Langlands.Correspondence.HenniartLadicClasses`: in `Langlands.Henniart.LocalNumerical`,
  `IsLadicContinuous` and `IsLadicDefinedOverFiniteExtension`.
- `Langlands.Correspondence.Laumon.NearbyCycles`: in `Langlands.Henniart.Laumon`,
  `arithmeticNearbyStalkComplex`, `rationalNearbyStalkAction`, `rationalStrictChartPoint`,
  `rationalStrictChartPoint_galois`, `strictChartSpecial` and `strictChartSpecialGalois`.
- `Langlands.Correspondence.Laumon.StrictTargetTrait`: in `Langlands.Henniart.Laumon`,
  `strictMaximalIdeal`, `strictResidueGalois`, `strictResidueRing`, `strictRingGalois` and
  `strictRingGalois_comp_endStrictRingHom`.
- `Langlands.Correspondence.Laumon.Traits`: in `Langlands.Henniart.Laumon`, `endField`,
  `endGenericClosure`, `endResidue`, `endRing`, `endStrictRing`, `endStrictRingHom`,
  `endUnramifiedField` and `laurentSeriesRatFuncAlgebra`.
- `Langlands.Correspondence.Laumon.VanishingCycles`: in `Langlands.Henniart.Laumon`,
  `VanishingCyclesMaps`, `VanishingCyclesMaps.IsSystem`, `VanishingCyclesMaps.act` and
  `vanishingCycles`.
- `Langlands.Weil.Representation.Basic`: in `Langlands`, `FiniteRepresentation`,
  `FiniteRepresentation.instAddCommGroupVObjRepFinite` and `FiniteRepresentation.representation`.

The Library declarations `chartNearbyCycles`, `nearbyCyclesAction`,
`arithmeticNearbyStalkAction`, `arithmeticNearbyStalkMove` and `arithmeticNearbyStalkTransport`
(`Langlands.Correspondence.Laumon.NearbyCycles`) are named in this page and in the docstrings.
They enter the statements only through the Library definitions `arithmeticNearbyStalkComplex`
and `rationalNearbyStalkAction`, and no declaration of this module refers to them directly.
The same holds for the declarations of the other Library modules that this page names:
`strictChartModel` and `traitNearbyModel`, the statements `RationalNearbyStalkGaloisStatement`
and `NearbyStalkGaloisStatement` (`Langlands.Correspondence.Laumon.NearbyCycles`),
`algebraicTraitNearbyModel` and `NearbyGenericFibreComparisonStatement`
(`Langlands.Correspondence.Laumon.NearbyGenericFibre`), the statements
`NearbyCyclesIntegralModelStatement`, `NearbyCyclesReductionStatement`,
`NearbyCyclesRationalizationStatement` and `NearbyCyclesCoefficientNaturalityStatement`
(`Langlands.Correspondence.Laumon.NearbyCycleCoefficients`), and `IsVanishingCyclesAction`,
`VanishingCyclesMaps.IsEquivariant` and `VanishingCyclesMaps.IsCoefficientCompatible`
(`Langlands.Correspondence.Laumon.VanishingCycles`). The last three enter the statements
through `VanishingCyclesMaps.IsSystem`.
