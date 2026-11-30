# Restriction of cohomology sheaves and generic stalks to an open

The module `Langlands.Correspondence.Laumon.CohomologySheafRestriction`, namespace
`Langlands.Henniart.Laumon`, compares the generic geometric stalk of an `ℓ`-adic sheaf on an
integral scheme with that of its restriction to a nonempty open, shows that the cohomology
sheaves `𝓗ⁿ` of bounded constructible complexes (`curveCohomologySheaf` of
`Langlands.Correspondence.Laumon.EulerPoincare`) commute with pullback, and applies both to the
extension by zero `j_!F` of a lisse sheaf `F` along an open immersion `j : U → X`
(`zeroExtendedLisse`): its cohomology sheaves are lisse on `U`, `j^*𝓗⁰(j_!F) ≅ F`,
`j^*𝓗ⁿ(j_!F) = 0` for `n ≠ 0`, and its generic rank is `rank F`.

It imports `Langlands.MathlibBase`, `Langlands.Correspondence.Laumon.EulerPoincare` and, from
weil-conjectures, `WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp` (the
comparison `upperStarCondensedModInverseIso` of pullback of `ℓ`-adic sheaves with pullback of
condensed modules) and `WeilConjectures.SixFunctors.ProEtale.Adic.SubobjectStalk` (additivity of
the `ℓ`-adic stalk functor `adicStalkFunctor`).

## Contents

**Generic points.** For an integral scheme `X` and a nonempty open `U`:

- `genericPoint_open_eq`: the generic point of `X`, as a point of `U`, is the generic point of
  `U`.
- `isIso_stalkSpecializes_of_eq`: the specialization map of stalks along an equality of points is
  an isomorphism.
- `openFunctionFieldIso : K(U) ≅ K(X)`: the stalk of `U` at its generic point, mapped by the
  specialization along `genericPoint_open_eq` and the inverse of the stalk map of `U.ι`.
- `SpecMap_openFunctionFieldIso_hom_fromSpecStalk`: through this isomorphism, the generic point
  `Spec K(U) → U` of `U` is the point `Spec K(X) → U` of `curveGenericPoint`
  (`Langlands.Correspondence.Laumon.BoundaryMonodromy`).
- `openAlgebraicClosureEquiv : K(U)^alg ≃ K(X)^alg`, extending `openFunctionFieldIso`
  (`IsAlgClosure.equivOfEquiv`), and `openGenericGeometricIso`, the induced isomorphism
  `Spec K(X)^alg ≅ Spec K(U)^alg`.
- `openGenericGeometricIso_hom_comp`: the generic geometric point of `X`
  (`genericGeometricPoint X`) is `openGenericGeometricIso` followed by the generic geometric point
  of `U` and the inclusion `U.ι`.

**Generic stalks.** For a prime `ℓ`:

- `stalkFunctorIsoComp`: for an isomorphism `e : Spec K ≅ Spec K'` of spectra of fields and a
  geometric point `y : Spec K' → Z`, the stalk of a sheaf at `e ≫ y` is its stalk at `y`.
- `finrank_genericStalk_eq_of_iso`, `finrank_genericStalk_eq_zero`: isomorphic `ℓ`-adic sheaves on
  an integral scheme have generic stalks of the same dimension, and the zero sheaf has generic
  stalk of dimension `0`.
- `genericStalkRestrictionIso : G_η̄ ≅ (G|_U)_η̄` for an `ℓ`-adic sheaf `G` on `X`, and
  `finrank_genericStalk_restriction`, the equality of dimensions.

**Cohomology sheaves and pullback.** For a morphism `f : X → Y` of schemes separated, quasi-compact
and locally of finite type over a field `k` of prime characteristic `p ≠ ℓ`:

- `homologyUpperStarComparison`: the natural isomorphism `𝓗ⁿ(−) ⋙ f^* ≅ Lf^* ⋙ 𝓗ⁿ(−)` on bounded
  constructible complexes, with values in condensed modules.
- `curveCohomologySheafUpperStarIso : f^*𝓗ⁿ(K) ≅ 𝓗ⁿ(Lf^*K)`, as `ℓ`-adic sheaves.

**A lisse sheaf in degree `0`.** For a lisse sheaf `F` on a quasi-compact quasi-separated scheme,
viewed as a complex in degree `0` (`lisseComplex`):

- `curveCohomologySheafLisseComplexIso : 𝓗⁰(F) ≅ F`;
- `isZero_curveCohomologySheaf_lisseComplex`: `𝓗ⁿ(F) = 0` for `n ≠ 0`.

**Extension by zero.** For `X` over a finite field `k` with `p ≠ ℓ`, separated, quasi-compact and
locally of finite type, an open `U` with inclusion `j` and a lisse sheaf `F` on `U`:

- `zeroExtendedLisseRestrictionIso : j^* j_!F ≅ F`, the inverse of the unit of the adjunction
  `j_! ⊣ j^*` (`boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction`, whose unit is
  an isomorphism).
- `zeroExtendedLisseCohomologyRestrictionIso : j^*𝓗ⁿ(j_!F) ≅ 𝓗ⁿ(F)`,
  `zeroExtendedLisseCohomologyZeroIso : j^*𝓗⁰(j_!F) ≅ F`, and
  `isZero_zeroExtendedLisseCohomology_restriction`: `j^*𝓗ⁿ(j_!F) = 0` for `n ≠ 0`.
- `isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction`: every `j^*𝓗ⁿ(j_!F)` is lisse, and
  `zeroExtendedLisseCohomologyZeroLisseIso`, the isomorphism `j^*𝓗⁰(j_!F) ≅ F` of lisse sheaves.
- For `X` integral and `U` nonempty, `finrank_genericStalk_zeroExtendedLisseCohomology`: the
  generic stalk of `𝓗ⁿ(j_!F)` has dimension `rank F` (`lisseRank`) for `n = 0` and `0` otherwise;
  and `genericRank_zeroExtendedLisse`: `r(j_!F) = rank F`.

## Proofs

The generic point of a nonempty open `U` of an integral scheme is the generic point of `X`
(Mathlib's `genericPoint_eq_of_isOpenImmersion`), and the stalk map of the open immersion `U.ι`
there is an isomorphism; this gives `K(U) ≅ K(X)`, which extends to algebraic closures. The
compatibility of the two generic points is Mathlib's
`Scheme.SpecMap_stalkSpecializes_fromSpecStalk` and `Scheme.Opens.fromSpecStalkOfMem_ι`; for the
geometric points one checks on rings that the extension of `K(U) ≅ K(X)` commutes with the
algebra maps into the algebraic closures (`IsAlgClosure.equivOfEquiv_algebraMap`). The generic
stalk of `G` is then its stalk at `openGenericGeometricIso ≫ η̄_U ≫ U.ι`, which is the stalk at
`η̄_U ≫ U.ι` (pullback along a composite, `ProEtale.upperStarComp`, and global sections of a
pullback along an isomorphism, `globalSectionsUpperStarIso`), which is the stalk of `U.ι^* G` at
`η̄_U` (`upperStarStalkIso`). The `finrank` statements follow from the linear equivalences given
by these isomorphisms; the zero sheaf has zero stalk since the stalk functor is additive.

The commutation of `𝓗ⁿ` with `f^*` composes: Mathlib's `Functor.mapDerivedCategoryHomologyFunctorIso`
for the exact functor `f^*` on condensed modules, the identification of the left derived pullback
with the functor induced on derived categories (`leftDerivedUpperStarIsoMapDerivedCategory`), and
the compatibility of the derived pullback with the bounded constructible pullback
(`boundedConstructibleUpperStarCompatibility`); `upperStarCondensedModInverseIso` translates back
to `ℓ`-adic sheaves. For a complex in degree `0`, `𝓗⁰` is the object and `𝓗ⁿ` vanishes for
`n ≠ 0` (Mathlib's `DerivedCategory.singleFunctorCompHomologyFunctorIso` and
`HomologicalComplex.isZero_single_obj_homology`).

For the extension by zero, `j^*𝓗ⁿ(j_!F) ≅ 𝓗ⁿ(j^*j_!F) ≅ 𝓗ⁿ(F)`; so `j^*𝓗⁰(j_!F) ≅ F` is lisse
(`IsAdicLisseSheaf.of_iso`) and the others are zero, hence lisse (`IsAdicLisseSheaf.of_isZero`).
The generic stalk of `𝓗ⁿ(j_!F)` is that of its restriction to `U`, so has dimension `rank F` for
`n = 0` and `0` otherwise, and the signed sum defining `genericRank` reduces to its `n = 0` term.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, literature id `laumon-1987-fourier-weil`, (2.2.1),
p. 155: the generic rank `r(F)` of a `ℚ̄_ℓ`-sheaf on a smooth connected curve is the rank of its
generic stalk, and `r(K)` of a complex is defined from its cohomology sheaves by additivity. The
value `r(j_!F) = rank F` is this definition evaluated on `j_!F`; Laumon does not write it out.
The comparisons of stalks and cohomology sheaves are standard facts of the six operations, proved
here for the Library's definitions.
