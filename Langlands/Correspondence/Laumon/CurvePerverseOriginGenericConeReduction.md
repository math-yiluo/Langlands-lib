# The generic cone at the origin from the injectivity of specialization

Module `Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeReduction`. The theorem
`Langlands.Henniart.Laumon.curvePerverseOriginGenericConeReduction` proves
`CurvePerverseOriginGenericConeReductionStatement` (module
`Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeInputs`), at its universe
parameter: the input `CurvePerverseOriginSpecializationMonoStatement` implies
`CurvePerverseOriginGenericConeStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs`).

In words: let `k` be a finite field, `ℓ ≠ char k` a prime, `K` an object of
`Dᵇc((fourierLine k).left)⟦ℚ̄_ℓ⟧` on the affine line `A¹_k` whose Weil realization is
curve-perverse, `K_T = localFourierOriginRestriction ℓ K = Lc^* K` its restriction along the chart
`c = endTraitToChart k .zero` of the henselian trait `T` at the origin, and `h` the hypothesis that
the restriction `traitSectionsRestriction` of `K_T` is invertible. Write
`s = traitSpecializationMap Λ K_T h : Lb^* Li^* K_T ⟶ K_T` for the specialization map and
`j = puncturedEndToTrait k .zero : η ⟶ T` for the generic point of the trait. If
`𝓗⁻¹(Lj^* s)` is a monomorphism, then the generic cone
`traitSpecializationGenericCone Λ K_T h = Lj^* Cone(s)` is isomorphic to
`(localFourierInput ℓ V)⟦1⟧` for a lisse sheaf `V` on `η`.

This is the argument of G. Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.2.1) and the proof of
Lemme (2.2.1.1), printed p. 155, together with A. Beilinson, J. Bernstein, P. Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), (4.0.1)–(4.0.2), printed p. 102: a perverse complex
on a curve has cohomology sheaves only in degrees `−1` and `0`, its `𝓗⁰` is punctual and `𝓗⁻¹`
is lisse on a dense open; with the injectivity of `𝓗⁻¹(K)_s̄ → 𝓗⁻¹(K)_η̄`, the long exact
cohomology sequence leaves only `𝓗⁻¹` in the generic cone.

## Auxiliary lemmas

- `isZero_homology_leftDerivedUpperStar`: for a morphism of schemes `g` and an object `K` of the
  derived category of condensed `Λ`-modules, if `Hⁿ(K)` is zero, so is `Hⁿ(Lg^* K)`. Proof:
  `Hⁿ(Lg^* K) ≅ g^* Hⁿ(K)` by `leftDerivedUpperStarHomologyIso` (the pullback is exact), and the
  additive functor `g^*` preserves zero objects.
- `isZero_homology_leftDerivedUpperStar_of_isZero_upperStar`: the same conclusion from the
  vanishing of `g^* Hⁿ(K)`, by the same isomorphism.
- `isZero_homology_leftDerivedUpperStar_comp`: if `Hⁿ(L(g ≫ f)^* K)` is zero, so is
  `Hⁿ(Lg^* Lf^* K)`, through the composition isomorphism `leftDerivedUpperStarComp`.
- `isZero_homology_obj₃_of_isZero` and `isZero_homology_obj₃_of_mono`: for a distinguished
  triangle `T₁ → T₂ → T₃ → T₁[1]` in the derived category `D(C)` of an abelian category, the
  exact segment `Hⁿ(T₂) → Hⁿ(T₃) → Hⁿ⁺¹(T₁) → Hⁿ⁺¹(T₂)` of Mathlib's long exact homology
  sequence (`DerivedCategory.HomologySequence.exact₃`) shows that `Hⁿ(T₃)` vanishes if `Hⁿ(T₂)`
  vanishes and either `Hⁿ⁺¹(T₁)` vanishes or `Hⁿ⁺¹(T₁ → T₂)` is a monomorphism
  (`DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff` identifies the latter with the
  vanishing of the connecting map `Hⁿ(T₃) → Hⁿ⁺¹(T₁)`).
- `isZero_homology_leftDerivedUpperStar_of_isZero_restrict`: for `K` in `Dᵇc(X)⟦ℚ̄_ℓ⟧`, an open
  `U ⊆ X` and a morphism `g : W ⟶ X` whose image lies in `U`, if the restriction
  `(U.ι)^*ᵃ[ℓ] 𝓗ⁿK` of the `n`-th cohomology sheaf `curveCohomologySheaf ℓ X K n` vanishes, then
  `Hⁿ(Lg^* K)` vanishes. Proof: transporting through the equivalence
  `adicSheafEquivCondensedMod ℓ U` and `upperStarCondensedModInverseIso`, the condensed pullback
  `U.ι^* Hⁿ(K)` is zero; hence `Hⁿ(L(U.ι)^* K)` is zero; `g` factors as
  `IsOpenImmersion.lift U.ι g ≫ U.ι`, and `leftDerivedUpperStarCompOfEq` with the first lemma
  gives the vanishing of `Hⁿ(Lg^* K)`.

## Proof of the reduction

Let `T` be the image under `Lj^*` of the triangle `traitSpecializationCone Λ K_T h`
(Mathlib's chosen cocone triangle on `s`), so
`T = (Lj^* Lb^* Li^* K_T → Lj^* K_T → Lj^* Cone(s) → ·)`; it is distinguished because `Lj^*` is a
triangulated functor.

1. **The generic term.** The affine line is smooth of relative dimension one over `k`
   (`AffineSpace.smoothOfRelativeDimension_over`). Since the Weil realization of `K` is
   curve-perverse, `exists_open_isZero_of_isCurvePerverse` (module
   `Langlands.Correspondence.Laumon.CurvePerverseLocalTerms`), applied with the Library theorem
   `closedStalkVanishing`, gives a nonempty open `V ⊆ A¹_k` on which `𝓗ⁱK` vanishes for all
   `i ≠ −1`. The composite `j ≫ c : η ⟶ A¹_k` equals `puncturedEndToLine k .zero`
   (`puncturedEndToTrait_comp_endTraitToChart_zero`), which sends every point to the generic
   point of `A¹_k` (`puncturedEndToLine_base`), and the generic point lies in the nonempty open
   `V`. By the composition lemma and the open-restriction lemma, `Hⁿ(Lj^* K_T) = 0` for
   `n ≠ −1`.
2. **The closed term.** By `stalkDimension_eq_zero_of_isCurvePerverse`, the stalk dimensions of
   `𝓗ⁱK` vanish at every closed point of `A¹_k` for `i ∉ {−1, 0}`, so `closedStalkVanishing` on
   the whole line `⊤` shows that `𝓗ⁱK` is zero. Three applications of the composition lemma
   rewrite `Hⁿ(Lj^* Lb^* Li^* Lc^* K)` as `Hⁿ(L(j ≫ b ≫ i ≫ c)^* K)`, which vanishes by the
   open-restriction lemma for `U = ⊤`. Hence `Hⁿ(Lj^* Lb^* Li^* K_T) = 0` for `n ∉ {−1, 0}`.
3. **The cone.** For `n ≠ −1`, `Hⁿ(Lj^* Cone(s)) = 0`: for `n = −2`, by
   `isZero_homology_obj₃_of_mono`, with `H⁻²(Lj^* K_T) = 0` from step 1 and the input hypothesis
   that `H⁻¹(Lj^* s)` is a monomorphism; for the other `n`, by `isZero_homology_obj₃_of_isZero`,
   with `Hⁿ(Lj^* K_T) = 0` from step 1 and `Hⁿ⁺¹(Lj^* Lb^* Li^* K_T) = 0` from step 2, since
   `n + 1 ∉ {−1, 0}`. Thus `Lj^* Cone(s)` is both `≥ −1` and `≤ −1` for the canonical
   t-structure (`DerivedCategory.isGE_iff`, `DerivedCategory.isLE_iff`).
4. **The lisse sheaf.** The generic cone is bounded constructible
   (`boundedConstructible_traitSpecializationGenericCone`, module
   `Langlands.Correspondence.Laumon.TraitSpecializationFibres`, applied to `K_T`, which is
   bounded constructible by `boundedConstructible_leftDerivedUpperStar_obj_of_scheme`). Take
   `V := curveCohomologySheaf ℓ η (Lj^* Cone(s)) (−1)`, the `ℓ`-adic sheaf attached to
   `H⁻¹(Lj^* Cone(s))`. It is constructible (`isAdicConstructibleSheaf_curveCohomologySheaf`),
   hence lisse because `η` is the spectrum of a field
   (`IsAdicConstructibleSheaf.isAdicLisseSheaf_of_isField`).
5. **The isomorphism.** A complex concentrated in degree `−1` is isomorphic to its `H⁻¹` placed in
   degree `−1` (`Langlands.Cohomology.HyperextSpectralSequence.isoSingleHomology`); the counit of
   `adicSheafEquivCondensedMod ℓ η` identifies `H⁻¹(Lj^* Cone(s))` with the condensed module of
   `V`; and the shift isomorphism `(DerivedCategory.singleFunctors _).shiftIso 1 (−1) 0` of the
   single-degree functors identifies the result with `(localFourierInput ℓ V)⟦1⟧`.

Only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

The two homology vanishing lemmas are in `DistinguishedTriangleHomologyVanishing`.
