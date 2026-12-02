# Finite stalk cohomology on a separably closed point

The module `Langlands.Correspondence.Laumon.FiniteStalkSections` computes the cohomology of the
coefficient complex of a complex on a separably closed point, for a finite discrete coefficient
ring. It derives finiteness of this cohomology, and a criterion for an endomorphism to act
trivially on it.

The stalk cohomology of the nearby cycles at a geometric point,
`nearbyStalkCohomology Λ f B x n` of the module `Langlands.Correspondence.Laumon.NearbyCycleContinuity`,
is by definition this cohomology for the pullback of the nearby-cycle complex to the point. For
`Λ = C(-, T)` with `T` finite, the results below therefore reduce its finiteness to the
constructibility of the nearby-cycle complex.

## Setting

`T` is a commutative topological ring, discrete and finite, and `Λ = C(-, T)` is its condensed
coefficient ring (`Profinite.continuousMapRingObj T`). For a scheme `Y`,
`finiteCoefficientModEquivalence Y T` of weil-conjectures identifies module objects over the
coefficient ring `Λ_Y` with sheaves of `T`-modules on `Y_proét`. `F` is a commutative ring that
is a field (`hF : IsField F`) and separably closed. The field is given in this form so that
`Spec (.of F)` uses the ring structure of `F` itself, as in the stalk complexes of the module
`Langlands.Correspondence.Laumon.NearbyCycles`, where `F` is the quotient ring
`strictResidueRing k`. `π = toSpecZ (Spec F)` is the structure map to `Spec ℤ`.

## Definitions

- `finiteCoefficientSections T Y`: the sections at the final object of `Y_proét` of the
  sheaf of `T`-modules attached to a `Λ_Y`-module object, a functor to `ULift T`-modules.
- `finiteConstantModule T Y`: the module object attached to the constant sheaf `T̲`.
- `coefficientSectionsForgetIso T Y`: the underlying abelian groups of the coefficient sections
  `condensedRingCoefficientSections Λ Y` and of `finiteCoefficientSections T Y` are naturally
  isomorphic. Both are `Hom(Λ_Y, -)`.
- `coefficientSectionsHomologyIso T Y n`: the resulting natural isomorphism of abelian groups
  `Hⁿ(RΓ(Y, W)) ≅ Hom(Φ⁻¹(T̲)[0], W⟦n⟧)`, an instance of
  `Langlands.CategoryTheory.rightDerivedHomologyForget₂Iso`.
- `pointSectionsCohomology Λ D n`: for a complex `D` on `Spec F` and any coefficient ring
  `Λ`, the `n`-th cohomology of `RΓ(Spec ℤ, Rπ_* D)`. `pointSectionsCohomologyMap Λ φ n` is the
  map induced by `φ : D ⟶ D'`. With `D` the pullback of a complex `C` to a point,
  `pointSectionsCohomology Λ D n` is by definition `pointStalkCohomology Λ f C x n`. With `D`
  the stalk of the nearby cycles, it is `nearbyStalkCohomology Λ f B x n`. Stating the lemmas
  for a general `Λ` keeps elaboration cheap.

## Theorems

All theorems below take `hF : IsField F` and `hsep : IsSepClosed F`.

- `finite_hom_regular_regular_point`: the endomorphisms of the regular module object `Λ_F`
  form a finite set.
- `finite_hom_regular_of_isFinitelyPresented`: morphisms from `Λ_F` to a finitely presented
  module object form a finite set.
- `singleRegularIsoLeftDerivedUpperStar`: `Λ_F[0] ≅ Lπ^*(Φ⁻¹(T̲)[0])`. This definition does not
  need `hF` or `hsep`.
- `finite_pointSectionsCohomology_iff`: `pointSectionsCohomology Λ D n` is finite if and only if
  `Hom(Λ_F, Hⁿ D)` is.
- `pointSectionsCohomologyMap_eq_id`: an endomorphism `φ` of `D` with `Hⁿ φ = 𝟙` induces the
  identity on `pointSectionsCohomology Λ D n`.
- `finite_pointSectionsCohomology_of_boundedConstructible`: for `D` bounded constructible,
  `pointSectionsCohomology Λ D n` is finite for every `n`.

All declarations are in the namespace `Langlands.Henniart.Laumon`.

## Proofs

**Endomorphisms of `Λ_F`.** For a separably closed field `F`, the functor `S ↦ Spec C(S, F)`
identifies profinite sets with a dense subsite of the pro-étale site of `Spec F`: the subsite of
quasi-compact quasi-separated objects (Bhatt–Scholze, Example 4.1.10). The full site is larger; an
infinite disjoint union of copies of `Spec F` lies outside this subsite. Density gives an
equivalence of sheaf categories (Bhatt–Scholze, Example 4.2.11), so the pullback from condensed
abelian groups to abelian sheaves on `(Spec F)_proét` is an equivalence. Since the adjunction is
monoidal, the pullback from condensed `Λ`-modules to `Λ`-module objects on `(Spec F)_proét` is
also an equivalence (`ProEtale.CondensedRing.isEquivalence_upperStarFromPointMod` of
weil-conjectures). The proof uses only that this pullback on module objects is fully faithful. A
fully faithful lax monoidal functor makes `Γ Λ →+* End(Λ_F)` bijective
(`Functor.bijective_regularEndRingHom_comp_mapFunctor`). The
constant maps `T →+* Γ C(-, T)` are surjective (`Profinite.continuousMapConstRingHom_surjective`).
So `End(Λ_F)` is the image of the finite ring `T`.

**Finitely presented targets.** `Λ_F` is projective
(`ProEtale.projective_regular_of_isSepClosed`). A finitely presented `M` is the cokernel of a map
`Λ_F^a ⟶ Λ_F^b`. `Hom(Λ_F, Λ_F^b)` is finite by `finite_hom_biproduct`, and `Hom(Λ_F, M)` is its
image by `finite_hom_of_epi`. Both lemmas are in `Langlands.CategoryTheory.RightDerivedSectionsTransfer`.

**The two criteria.** Both are instances of the composite results of
`Langlands.CategoryTheory.RightDerivedSectionsTransfer`, with:

- `H = finiteCoefficientSections T specZ` and its exact left adjoint `Φ⁻¹ ∘ const`
  (`constantSheafCompInverseAdjunction`);
- `G = condensedRingCoefficientSections Λ specZ`, related to `H` by
  `coefficientSectionsForgetIso`;
- the derived adjunction `Lπ^* ⊣ Rπ_*` (`derivedUpperStarLowerStarAdjunction`);
- the projective object `P = Λ_F`;
- the isomorphism `singleRegularIsoLeftDerivedUpperStar`.

That isomorphism composes the inverse of `π^* Λ_ℤ ≅ Λ_F` (`upperStarObjRegularIso`), the image
under `π^*` of `Λ_ℤ ≅ Φ⁻¹(T̲)` (`regularIsoInverseConstant`), and the derived pullback of a
complex in degree `0` (`leftDerivedUpperStarSingleIso`).

`coefficientSectionsForgetIso` identifies both functors with `Hom(Λ_Y, -)`. It uses
`regularIsoInverseConstant`, the adjunction `Φ⁻¹ ∘ const ⊣ Γ ∘ Φ`
(`Adjunction.preadditiveCoyonedaObjIso`), and `Hom(T, -) ≅ forget` on `ULift T`-modules
(`ModuleCat.preadditiveCoyonedaObjSelfIso`).

**Finiteness for bounded constructible complexes.** The cohomology sheaves of a bounded
constructible complex are constructible (`mem_boundedConstructible_iff`). The pullback of a
constructible module object to a separably closed point is finitely presented
(`ProEtale.CondensedRing.isFinitelyPresented_upperStar_of_isConstructibleModuleObject`, applied to the
identity of `Spec F`, with `CondensedRing.upperStarId`). Then `Hom(Λ_F, Hⁿ D)` is finite, and
`finite_pointSectionsCohomology_iff` concludes.

## References

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  99–201; arXiv:1309.1198v2, Example 4.1.10 (profinite sets as the quasi-compact quasi-separated
  objects of the pro-étale site of a separably closed field) and Example 4.2.11 (the resulting
  equivalence of sheaf categories).
