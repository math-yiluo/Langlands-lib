# The strict-local nearby-stalk formula for finite coefficients

The module `Langlands.Correspondence.Laumon.StrictNearbyStalkFormula` proves the proposition
`Langlands.Henniart.Laumon.StrictNearbyStalkFormulaStatement` of
`Langlands.Correspondence.Laumon.NearbyCycles`, as the theorem
`Langlands.Henniart.Laumon.strictNearbyStalkFormula`.

## The statement

Let `T` be a finite discrete commutative ring, `Λ = T̲` its condensed coefficient ring
(`Profinite.continuousMapRingObj T`), `k` a finite field, `ι : A →+* R^nr` a ring map to the
strict target ring, `f : X ⟶ Spec A` a chart and `B` a complex of `Λ`-module objects on `X_proét`
whose image under the finite-coefficient equivalence `Φ` is bounded below of étale origin. Let
`x : Spec F ⟶ X^nr_s` be a geometric point of the special fibre of the chart `X^nr` (`F` separably
closed) and `i : X^nr_s ⟶ X^nr` the projection of the special fibre. Let
`X^nr_η̄ = (X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_s` be the geometric generic fibre and
`j : X^nr_η̄ ⟶ X^nr` its projection, induced by the factorization `Spec Ω_s ⟶ Spec K^nr ⟶ S^nr`
(the composite of the base changes of these two maps). Let `Z = X^nr_(x)` be the strict
localization of `X^nr` at the geometric point `x ≫ i`, `U = Z ×_{X^nr} X^nr_η̄` the strict-local
geometric generic fibre, `a : U ⟶ Z` the pullback projection, `s : Spec F ⟶ Z` the closed point
and `K` the restriction of `B` to `U`. Then

1. the restriction `strictNearbyStalkRestriction Λ x B` from the stalk at `x` of the nearby cycles
   to the germ `Ls^* Ra_* K` is an isomorphism, and
2. the germ map `strictLocalNearbyGermMap Λ x B : RΓ(U, K) ⟶ RΓ(Spec F, Ls^* Ra_* K)` of
   coefficient complexes is an isomorphism.

The hypothesis `IsUnit (ringChar k : T)` of the statement is not used by the proof.

## Declarations

- `Langlands.Henniart.Laumon.isIso_strictLocalNearbyGermMap_of_bijective T x B h`: the germ map is
  an isomorphism if, for every `m : ℤ`, `Ls^*` is bijective on morphisms
  `Lπ_Z^*(Λ[0]⟦m⟧) ⟶ Ra_* K`, where `Λ[0]` is the module `Φ⁻¹(T̲)` on `Spec ℤ` in degree `0`
  (`Langlands.Henniart.Laumon.regularSpecZ`) and `π_Z : Z ⟶ Spec ℤ` is the structure map.
- `Langlands.Henniart.Laumon.exists_comp_closedGeometricPoint_eq_strictLocalClosedPoint x`: the
  closed point `s` factors as `g ≫ s₀` through the closed geometric point
  `s₀ : Spec κ ⟶ Z` of the strict henselization, `κ` its residue field.
- `Langlands.Henniart.Laumon.isIso_strictLocalNearbyGermMap T x B hB`: claim 2, for `B` with `Φ(B)`
  bounded below of étale origin.
- `Langlands.Henniart.Laumon.strictNearbyStalkFormula`: the statement, combining claim 1
  (`Langlands.Henniart.Laumon.isIso_strictNearbyStalkRestriction`, module
  `Langlands.Correspondence.Laumon.StrictNearbyStalkRestriction`) and claim 2.

## Proof of claim 2

By definition, the germ map is `RG(φ)`, where `G` is the coefficient sections functor on
`Spec ℤ`, `α`, `β` are the composition isomorphisms `Lπ_U^* ≅ La^* Lπ_Z^*` and
`Lπ_F^* ≅ Ls^* Lπ_Z^*` (`AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq`),
`h : Lπ_Z^* Rπ_{U*} K ⟶ Ra_* K` is the adjoint under `La^* ⊣ Ra_*` of the composite

`α⁻¹ ≫ ε_K : La^* Lπ_Z^* Rπ_{U*} K ⟶ Lπ_U^* Rπ_{U*} K ⟶ K`

of the component of `α⁻¹` at `Rπ_{U*} K` and the counit `ε` of `Lπ_U^* ⊣ Rπ_{U*}` at `K`, and
`φ : Rπ_{U*} K ⟶ Rπ_{F*} Ls^* Ra_* K` is the adjoint under `Lπ_F^* ⊣ Rπ_{F*}` of
`β ≫ Ls^* h : Lπ_F^* Rπ_{U*} K ⟶ Ls^* Lπ_Z^* Rπ_{U*} K ⟶ Ls^* Ra_* K`.

**Reduction** (`isIso_strictLocalNearbyGermMap_of_bijective`). By
`Langlands.Henniart.Laumon.isIso_condensedRingCoefficientSections_rightDerivedFunctor_map` it
suffices that post-composition with `φ⟦n⟧` is bijective on `Hom(Λ[0], (Rπ_{U*} K)⟦n⟧)` for every
`n`; by `Langlands.CategoryTheory.bijective_comp_shift_iff` this is post-composition with `φ` on
`Hom(Λ[0]⟦-n⟧, Rπ_{U*} K)`, and by `Langlands.CategoryTheory.bijective_comp_homEquiv_iff`, applied
to the adjunctions `Lπ_U^* ⊣ Rπ_{U*}`, `La^* ⊣ Ra_*`, `Lπ_F^* ⊣ Rπ_{F*}` and the isomorphisms
`α`, `β`, it is the bijectivity of `Ls^*` on `Hom(Lπ_Z^*(Λ[0]⟦-n⟧), Ra_* K)`.

**The target is of étale origin.** `K = Lq^* Lp^* B` for the projection `p : X^nr ⟶ X` and the
composite `q = a ≫ p_Z : U ⟶ X^nr`, where `p_Z : Z ⟶ X^nr` is the strict localization map, so
`Φ(K)` is bounded below of étale origin
(`AlgebraicGeometry.ProEtale.plusEtaleOrigin_finiteCoefficientDerivedEquivalence_leftDerivedUpperStar_obj`,
twice). The morphism `a` is the base change along `p_Z` of the projection `j` from the geometric
generic fibre, and `j` is the composite of the base changes of the morphisms of affine schemes
`Spec Ω_s ⟶ Spec K^nr` and `Spec K^nr ⟶ S^nr`; hence `a` is affine
(`MorphismProperty.IsStableUnderBaseChange.of_isPullback` for `IsAffineHom`,
`isAffineHom_of_isAffine`), so quasi-compact and quasi-separated, and `Φ(Ra_* K)` is bounded below
of étale origin
(`AlgebraicGeometry.ProEtale.plusEtaleOrigin_finiteCoefficientDerivedEquivalence_rightDerivedLowerStar_obj`).

**The closed point.** The evaluation of the strict henselization at the geometric point is a local
homomorphism to `F`, since an element is a unit exactly when its value is nonzero
(`AlgebraicGeometry.Scheme.isUnit_iff_strictHenselizationEval_ne_zero`). It therefore factors
through the residue field (`IsLocalRing.ResidueField.lift`), which gives
`exists_comp_closedGeometricPoint_eq_strictLocalClosedPoint`. With
`AlgebraicGeometry.Etale.isIso_globalSectionsUpperStarMap_comp_closedGeometricPoint` (module
`Langlands.Cohomology.EtaleStrictlyHenselianHom`), the restriction of global sections of étale
sheaves along `s` is an isomorphism; the strict henselization is a strictly henselian local ring by
an instance of weil-conjectures (`WeilConjectures.AlgebraicGeometry.Sites.StrictHenselizationFunctoriality`).

**Conclusion.** For each `m`, the isomorphism `Lπ_Z^*(Λ[0]⟦m⟧) ≅ (Lπ_Z^* Λ[0])⟦m⟧` (shift
compatibility of `Lπ_Z^*`) and `Langlands.CategoryTheory.bijective_map_shift_left_iff` for `Ls^*`
replace the question by the bijectivity of `Ls^*` on `Hom(Lπ_Z^* Λ[0], (Ra_* K)⟦-m⟧)`. The target
is still of étale origin, since `D(Φ)` commutes with shifts and objects of étale origin are stable
under shifts (`ObjectProperty.le_shift`). This bijectivity is
`Langlands.Henniart.Laumon.bijective_leftDerivedUpperStar_map_regularSpecZ` (module
`Langlands.Correspondence.Laumon.StrictlyHenselianCondensedHom`) for the strictly henselian local
ring `Z = Spec 𝒪^{sh}`.

In the last step the instance `IsStrictlyHenselianLocalRing` is passed explicitly: when it is left
to unification, the ring structure of the strict henselization is found by a different path and
instance search does not find the strictly henselian instance.
