# Specialization at the origin from the vanishing-cycle degree

The module `Langlands.Correspondence.Laumon.CurvePerverseOriginSpecializationMonoReduction`
proves `CurvePerverseOriginSpecializationMonoReductionStatement` (module
`CurvePerverseOriginSpecializationMonoReductionStatement`): `PerverseFiniteTraitVanishingDegreeStatement`
implies `CurvePerverseOriginSpecializationMonoStatement`, in the same universe `u`. The
mathematics is the exact sequence of Laumon 1987, (2.3.2), printed pp. 159–160: when the
vanishing-cycle stalk at a closed point is concentrated in degree `−1`, the specialization map is
injective on `𝓗⁻¹`.

The notation is that of the statement's Markdown page. `k` is a finite field, `ℓ ≠ char k` a
prime, `Λ = Profinite.padicAlgClRingObj ℓ`, `T = endTrait k .zero` the henselian trait of the
affine line at the origin, `η = puncturedEnd k .zero` its generic point,
`j = puncturedEndToTrait k .zero`, and `s = traitSpecializationMap Λ K_T h` the specialization map
of a complex `K_T` on `T` for a proof `h` that `traitSectionsRestriction Λ K_T` is invertible.
`Ω = endGenericClosure k` is the separable closure of the fraction field `endField k` of `T`.

## Declarations

| Declaration | Content |
| --- | --- |
| `finiteFourierTargetTrait_self_zero` | `finiteFourierTargetTrait k k 0 = endTraitToChart k .zero`: the henselian trait of the affine line at the rational point `0` is the origin end trait |
| `isZero_of_isZero_upperStar_of_surjective` | a sheaf of `Λ`-modules on `Y` is zero when its pullback along a quasi-compact morphism `g : W ⟶ Y` that is surjective on points is zero |
| `isZero_traitGenericFibreCohomology_of_isZero_vanishingCycles` | for bounded constructible `K` on `T` and `h` as above, if the degree `n` cohomology of the stalk at the geometric closed point (`traitStrictClosedPoint`) of the identity-chart vanishing cycles of `K` is zero, then so is the degree `n` cohomology of `traitGenericFibreComplex Λ` of the generic cone `traitSpecializationGenericCone Λ K h` |
| `endGenericClosurePoint_surjective` | `Spec Ω ⟶ η` is surjective on points |
| `isZero_homology_of_isZero_traitGenericFibreCohomology` | for bounded constructible `C` on `η`, if the degree `n` cohomology of `traitGenericFibreComplex Λ C` is zero, then so is the cohomology sheaf `H^n(C)` |
| `isZero_endTraitVanishingCycles_of_perverseFiniteTraitVanishingDegree` | `PerverseFiniteTraitVanishingDegreeStatement` at `κ = k`, `a = 0`, rewritten along `finiteFourierTargetTrait_self_zero` |
| `isZero_originVanishingCycles_of_isZero_endTraitVanishingCycles` | the same vanishing for `localFourierOriginRestriction ℓ K`, which is definitionally the pullback along `endTraitToChart k .zero` |
| `isZero_originVanishingCycles_of_perverseFiniteTraitVanishingDegree` | the composite of the two previous results: for curve-perverse `K` on the affine line and `n ≠ −1`, the degree `n` stalk cohomology of the identity-chart vanishing cycles of `K_T = localFourierOriginRestriction ℓ K` at `traitStrictClosedPoint` is zero |
| `curvePerverseOriginSpecializationMonoReduction` | the theorem `CurvePerverseOriginSpecializationMonoReductionStatement` |

## The proof

**The trait at the origin.** `finiteFourierTargetTrait k k 0` and `endTraitToChart k .zero` are
both `Spec` of a ring map out of the polynomial ring followed by the inverse of
`affineLine.isoSpecPolynomial k`. The two ring maps agree on constants and send the variable to
`endConstantHom k 0 + endUniformizer k .dualZero` and to `endUniformizer k .zero`, which are equal
since the constant is zero and the uniformizers do not depend on the end. The proof is
`Polynomial.ringHom_ext` after `congr`. The geometric closed point `finiteFourierTargetPoint k` is
definitionally `traitStrictClosedPoint`.

**Rewriting the hypothesis.** `PerverseFiniteTraitVanishingDegreeStatement` is stated with the
codomain `(fourierLine k).left` and `localFourierOriginRestriction ℓ K` with the codomain
`affineLine k`; the two schemes are definitionally equal. The proof rewrites along
`finiteFourierTargetTrait_self_zero` with the codomain written `(fourierLine k).left`, and changes
the codomain in a separate step that is a definitional equality. Doing both at once leaves the
kernel a definitional check that does not finish.

**From the vanishing cycles to the geometric generic fibre.**
`isZero_traitGenericFibreCohomology_of_isZero_vanishingCycles` composes isomorphisms of stalk
cohomology:

1. `isIso_traitSpecializationExtension_of_isCompl`, with
   `isCompl_endClosedPoint_puncturedEndToTrait`, identifies the cone of `s` with the extension by
   zero `j_!` of the generic cone, and `isIso_chartConeMaps_map_traitSpecializationQuotient` then
   makes the quotient map of the specialization triangle an isomorphism from the identity-chart
   vanishing cycles of `K` to those of this extension by zero;
2. the strict special fibre of an extension by zero vanishes
   (`isZero_strictSpecialPullback_openImmersionLowerShriek`), so the second map of the
   vanishing-cycles triangle, from nearby to vanishing cycles, is an isomorphism for it
   (`isIso_chartVanishingTriangle_mor₂_of_isZero`);
3. `isIso_traitGenericFibreComparison` identifies the stalk at the geometric closed point of these
   nearby cycles with `traitGenericFibreComplex Λ` of the generic cone.

Each step is `pointStalkCohomologyMapIso` or `DerivedCategory.homologyFunctor` applied to the
isomorphism.

**The geometric generic fibre detects cohomology on `η`.** In
`isZero_homology_of_isZero_traitGenericFibreCohomology`, let `g : Spec Ω ⟶ η` be the spectrum of
the inclusion `endField k → Ω`. The isomorphism `finiteFourierTargetGenericFibreIso k` from the
geometric generic fibre `traitNearbyGeneric` to `Spec Ω` composed with `g` is
`traitGeometricGenericPoint k` by definition. The derived sections functors
(`rightDerivedLowerStarCompCoefficientSectionsIso`), `leftDerivedUpperStarCompOfEq` and
`derivedCoefficientSectionsUpperStarIsoOfIsIso` then identify the cohomology of
`traitGenericFibreComplex Λ C` with `pointSectionsCohomology Λ (Lg^* C)`. The field `Ω` is
separably closed, and `Lg^* C` is bounded constructible
(`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`), so
`isZero_homology_of_isZero_pointSectionsCohomology` (module `PointStalkDetection`) gives
`H^n(Lg^* C) = 0`, that is `g^* H^n(C) = 0` by `leftDerivedUpperStarHomologyIso`. The morphism `g`
is affine, hence quasi-compact, and surjective because `η` has one point, so
`isZero_of_isZero_upperStar_of_surjective` gives `H^n(C) = 0`. That lemma transports the module
to an `ℓ`-adic sheaf by `adicSheafEquivCondensedMod` and `upperStarCondensedModInverseIso` and
applies `AlgebraicGeometry.ProEtale.isZero_of_forall_isZero_adicUpperStar` to the one-member
family `g`.

**The main theorem.** Given `PerverseFiniteTraitVanishingDegreeStatement`, a curve-perverse `K`
and `h`, the restriction `K_T` is bounded constructible
(`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`), and so is the generic cone
(`boundedConstructible_traitSpecializationGenericCone`). Let `T'` be the image under `Lj^*` of the
cone triangle `traitSpecializationCone Λ K_T h`; it is distinguished, its first map is `Lj^* s`
and its third object is the generic cone. The three results above, in degree `−2`, give
`H^{−2}` of the generic cone zero. Then the connecting map `H^{−2}(T'.obj₃) → H^{−1}(T'.obj₁)` is
zero, and `DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff` makes
`H^{−1}(Lj^* s)` a monomorphism.

The source is G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210. Page numbers are those printed on the
pages.
