# Concentration of the finite-trait vanishing cycles from the sections of `𝓗⁻¹`

The module `Langlands.Correspondence.Laumon.PerverseStrictTraitSectionsReduction` proves
`PerverseFiniteTraitVanishingDegreeSectionsReductionStatement`
([statement](PerverseStrictTraitSectionsStatement.md)) as
`Langlands.Henniart.Laumon.perverseFiniteTraitVanishingDegreeSectionsReduction`. The statement
says that `PerverseStrictTraitSectionsInjectiveStatement` implies
`PerverseFiniteTraitVanishingDegreeStatement`.

- The premise: let `F` be a complex on the affine line `A` with perverse Weil realization, and
  `G = 𝓗⁻¹F`. Pull `G` back to the strict trait `Spec (endStrictRing κ)` at the finite point
  under `a`. Then restricting sections of this pullback to the geometric generic point
  `Spec (endGenericClosure κ)` is injective.
- The conclusion: the stalk cohomology at the geometric special point of the vanishing cycles of
  `F` vanishes in every degree other than `−1`.

The module first derives `PerverseFiniteTraitSpecializationInjectiveStatement` from the premise:
specialization at the geometric special point is injective on cohomology in degree `−1`. It then
applies `perverseFiniteTraitVanishingDegreeReduction`
([module](PerverseFiniteTraitVanishingDegreeReduction.md)). That theorem is the exact-sequence
argument of Laumon (1987), (2.3.2), printed pp. 159–160. Injectivity of specialization in
degree `−1` reflects the fact that `𝓗⁻¹` of a perverse complex has no nonzero section supported
on a closed point; the premise states this on the strict trait.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`. Throughout, `Λ` is a
commutative monoid object of condensed abelian groups (the coefficients), `Λ_X` the regular
module on a scheme `X`, `f^*` the pullback of modules and `RΓ_X` the right derived coefficient
sections on `X`.

The core lemma:

- `schemeSectionScalars`: the ring `Γ Λ` acting on `Λ_X` through scalar sections, which makes
  the coefficient sections on `X` into `Γ Λ`-modules.
- `injective_homology_sections_unit`: let `K` be a complex on `X` with cohomology in degrees
  `≥ −1`, and `j : U ⟶ X`. If pullback along `j` kills no nonzero morphism `Λ_X ⟶ 𝓗⁻¹K`, then
  `H⁻¹ RΓ_X` of the unit `K ⟶ Rj_* Lj^* K` is injective.

Pullback and vanishing of morphisms:

- `upperStar_comp_map_eq_zero`, `upperStar_map_map_eq_zero`: compatibility of "the pullback of
  `a` is zero" with the composition isomorphism `(f ≫ g)^* ≅ g^* ⋙ f^*`.
- `eq_zero_of_upperStar_map_eq_zero_of_isIso`: pullback along an isomorphism kills no nonzero
  morphism.
- `eq_zero_of_upperStar_map_eq_zero_of_injective`: if the sections of the unit `G ⟶ g_* g^* G`
  are injective, then pullback along `g` kills no nonzero morphism `Λ_Y ⟶ G`.
- `eq_zero_of_upperStar_map_eq_zero_of_transport`: let `σ : Y ⟶ X` be an isomorphism, and let
  `j : U ⟶ X`, `g : V ⟶ Y` and `δ : V ⟶ U` satisfy `g ≫ σ = δ ≫ j`, with `σ^* M ≅ G`. If
  pullback along `g` kills no nonzero section of `G`, then pullback along `j` kills no nonzero
  section of `M`.

The predicate and its transport:

- `UpperStarKillsNoSection Λ M g`: pullback along `g` kills no nonzero morphism `Λ_Y ⟶ M`.
- `UpperStarKillsNoSectionOfPullback Λ π N g`: the same for the module `π^* N`.
- `upperStarKillsNoSection_of_injective`, `UpperStarKillsNoSection.of_iso`: the predicate from
  injectivity of the sections of the unit, and its invariance under isomorphism of modules.
- `upperStarKillsNoSectionOfPullback_of_comp`: let `π₀ : Y ⟶ W` and `T : W ⟶ Z`. If the
  predicate holds for `(π₀ ≫ T)^* 𝓗ⁿB`, it holds for `π₀^* 𝓗ⁿ(LT^* B)`. This uses
  `CondensedRing.upperStarComp` and `leftDerivedUpperStarHomologyIso`.
- `upperStarKillsNoSection_homology_of_transport`: the transport lemma above for the modules
  `𝓗ⁿ(Lp^* B)` and `π^* 𝓗ⁿB`, where `σ ≫ p = π`.

Sections:

- `injective_hom_of_isIso`, `injective_comp_hom`: injectivity of isomorphisms and composites of
  module maps.
- `injective_homology_map_of_natIso`: injectivity of `Hⁿ(Φ φ)` is unchanged by replacing the
  functor `Φ` with an isomorphic one.
- `injective_homology_sections_comp_map_inv`: injectivity of `Hⁿ RΓ_X(v)` gives that of
  `Hⁿ RΓ_X(v ≫ G e⁻¹)` for an isomorphism `e`.
- `derivedCoefficientSectionsUpperStarNatIsoOfIsIso`: `L f^* ⋙ RΓ_X ≅ RΓ_Y` for an isomorphism
  `f : X ⟶ Y`.
- `finiteFourierTargetPointSectionsIso`: on the identity chart `X` of `Spec (endRing κ)` with
  closed immersion `i` of its special fibre, `Li^* ⋙ Lx^* ⋙ R(toSpecZ)_* ⋙ RΓ ≅ RΓ_X`, where `x`
  is the geometric special point. It composes the composition isomorphisms of derived pullback
  and pushforward, and the identification `s ≫ q⁻¹ = x ≫ i` of the special point `s` of the
  strict trait through the chart isomorphism `q`. It also uses
  `strictlyHenselianDerivedCoefficientSectionsIso`: sections over the strictly henselian strict
  trait are sections at its closed point. The residue ring is an algebraically closed field.

The identity chart:

- `finiteFourierTargetGenericInclusion`: the inclusion `X_η̄ ⟶ X` of the geometric generic fibre
  of the identity chart.
- `endStrictTraitProjection`: the morphism `endStrictTrait κ ⟶ Spec (endRing κ)` given by
  `endStrictRingHom κ`.
- `finiteFourierTargetChartIso_hom_comp`, `finiteFourierTargetChartIso_inv_comp`: the chart
  isomorphism `q : X ≅ endStrictTrait κ` lies over `Spec (endRing κ)`.
- `fourierStrictGenericPoint_comp_chartIso_inv`: the geometric generic point of the strict trait,
  carried to `X` by `q⁻¹`, factors through `X_η̄`.
- `upperStarKillsNoSection_finiteFourierTargetGenericInclusion`: let `B` be a complex on
  `Spec (endRing κ)`. Suppose pullback to the geometric generic point of the strict trait kills
  no nonzero section of the pullback of `𝓗⁻¹B`. Then pullback along `X_η̄ ⟶ X` kills no nonzero
  section of `𝓗⁻¹` of the pullback of `B` to `X`.
- `injective_homology_finiteFourierTargetSpecialization`: if moreover `B` has cohomology in
  degrees `≥ −1`, then specialization of `B` at the geometric special point is injective on
  `H⁻¹`.

The reduction:

- `isGE_neg_one_of_isCurvePerverse`: a complex on a curve with perverse Weil realization has
  cohomology in degrees `≥ −1`.
- `perverseFiniteTraitSpecializationInjective_of_sections`: the premise implies
  `PerverseFiniteTraitSpecializationInjectiveStatement`.
- `perverseFiniteTraitVanishingDegreeSectionsReduction`: the proof of
  `PerverseFiniteTraitVanishingDegreeSectionsReductionStatement`.

## Proof

**Core lemma.** By `rightDerivedCoyonedaSectionsAddEquiv` (with scalars
`schemeSectionScalars Λ X`), `H⁻¹ RΓ_X(K)` is identified with `Hom(Λ_X[0], K[−1])`, naturally in
`K`. Under this identification `H⁻¹ RΓ_X` of the unit acts by composition with the shifted unit.
So let `u : Λ_X[0] ⟶ K[−1]` with `u ≫ unit[−1] = 0`. Shifting gives `u' : Λ_X[0][1] ⟶ K` with
`u' ≫ unit = 0`. A triangle identity of the adjunction `Lj^* ⊣ Rj_*` then gives `Lj^* u' = 0`.
By `leftDerivedUpperStarIsoMapDerivedCategory` and `mapDerivedCategoryHomologyFunctorIso`, this
gives `j^*(H⁻¹ u') = 0`. Composed with the isomorphism `Λ_X ≅ H⁻¹(Λ_X[0][1])`, `H⁻¹ u'` is a
morphism `Λ_X ⟶ 𝓗⁻¹K` killed by `j^*`. So it is zero, and `H⁻¹ u' = 0`. The source `Λ_X[0][1]`
is concentrated in degree `−1` and `K` has cohomology in degrees `≥ −1`. So
`HyperextAbutment.eq_zero_of_homologyFunctor_map_eq_zero` gives `u' = 0`, hence `u = 0`.

**Specialization.** Let `B = L T^* F` with `T = finiteFourierTargetTrait k κ a`. `B` has
cohomology in degrees `≥ −1` by `isGE_neg_one_of_isCurvePerverse`, since derived pullback is
exact. Let `K` be the pullback of `B` to the identity chart `X`. Unfolded,
`nearbySpecialization` is `Li^*` applied to the unit `K ⟶ Rj_* Lj^* K` followed by `Rj_*` of an
isomorphism (`NearbyCyclesModel.twistSpecializationMap`). Here `j = X_η̄ ⟶ X`. The map on
sections at the geometric special point is the image of this morphism under
`Li^* ⋙ Lx^* ⋙ R(toSpecZ)_* ⋙ RΓ`. By `injective_homology_map_of_natIso` with
`finiteFourierTargetPointSectionsIso`, its injectivity on `H⁻¹` reduces to injectivity on `H⁻¹`
of `RΓ_X` of that morphism. By `injective_homology_sections_comp_map_inv` it reduces further to
`RΓ_X` of the unit, and `injective_homology_sections_unit` gives that.

**From the premise.** Its injectivity gives the predicate `UpperStarKillsNoSection` for the
pullback of `𝓗⁻¹F` along `Spec (endStrictRing κ) ⟶ Spec (endRing κ) ⟶ A` and the geometric
generic point (`upperStarKillsNoSection_of_injective`).
`upperStarKillsNoSectionOfPullback_of_comp` moves the composite inside: the predicate holds for
the pullback along `endStrictTraitProjection κ` of `𝓗⁻¹B`.
`upperStarKillsNoSection_finiteFourierTargetGenericInclusion` carries it to `X` and `X_η̄` along
the chart isomorphism. It uses `finiteFourierTargetGenericFibreIso` between the geometric generic
fibre of `X` and the geometric generic point of the strict trait. This is the hypothesis of
`injective_homology_finiteFourierTargetSpecialization`.

**Implementation note.** The premise's type writes the strict trait in two ways:
`endStrictTrait κ` in the adjunction for `fourierStrictGenericPoint κ`, and
`Spec (.of (endStrictRing κ))`, elaborated within the statement, in the coefficient sections and
the composite. The two are definitionally equal, but the kernel's check that they agree is slow
when they differ under a pullback functor. So the proof fixes the base scheme explicitly at each
step. `upperStarKillsNoSection_of_injective` is applied with base `endStrictTrait κ`. The
hypothesis of `upperStarKillsNoSectionOfPullback_of_comp` writes its base as `id Y`, so
unification takes `Y` from the morphism `π₀` and not from the generic point. The result is then
restated with `endStrictTraitProjection κ`, which compares the two forms only as arguments of
definitions.
