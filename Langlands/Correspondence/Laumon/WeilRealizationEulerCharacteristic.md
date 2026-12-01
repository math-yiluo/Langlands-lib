# Euler characteristics of Weil realizations of sheaves and extensions by zero

The module `Langlands.Correspondence.Laumon.WeilRealizationEulerCharacteristic` relates the
`ℓ`-adic Euler characteristic `Langlands.Henniart.Laumon.compactEulerCharacteristic` of
[`EulerPoincare`](EulerPoincare.md) to the Euler characteristic of Weil complexes of
[`WeilCompactEuler`](WeilCompactEuler.md). It handles extensions by zero and the cohomology sheaves
of a restriction. Throughout, `k` is a finite field, `ℓ ≠ char k` is a prime, and
`X : Over (Spec (.of k))` is separated, of finite type and quasi-compact over `k`.

## Results

In `AlgebraicGeometry.WeilComplex`, for a separated `k₀`-scheme `X` of finite type:

- `finiteBaseNativeDescentHomologyCondensedIso P n`: the condensed model of the `n`-th cohomology
  sheaf of the native descent of `P` is the pullback to the geometric fibre, with its Frobenius
  structure, of the `n`-th cohomology sheaf of `P`. It composes
  `ProEtaleWeilSheaf.homologyFunctorCompToCondensedIso`, the comparison
  `finiteBaseNativeDescentComparison`, and the commutation of the exact functor
  `CondensedRing.geometricFiberWeilLowerStar` with cohomology
  (`Functor.mapDerivedCategoryHomologyFunctorIso`).
- `finiteBaseNativeDescentSingleIso P Q n M β e`: let `Q` be isomorphic to a sheaf `M` placed in
  degree `0`, with `M ≅ 𝓗^n P`. Then the native descent of `Q` is the `n`-th cohomology sheaf of
  the native descent of `P`, placed in degree `0`. This is `finiteBaseNativeDescentShiftedSheafIso`
  with shift `0`, applied to the previous isomorphism.

In `Langlands.Henniart.Laumon`:

- `compactEulerCharacteristic_eq_weilRealization` (by `rfl`):
  `compactEulerCharacteristic k ℓ X K` is `WeilComplex.compactEulerCharacteristic` of the Weil
  realization `(weilRealization k ℓ X).obj K`.
- `compactEulerCharacteristic_openOverLowerShriek`: let `U` be an open of `X` with inclusion
  `j = openOverHom X U`, and `L` a bounded constructible complex on `U`. Then
  `χ_c(X_k̄, j_! L) = χ_c(U_k̄, L)`. `weilRealizationOpenImmersionIso` identifies the Weil
  realization of `j_! L` with the compactly supported direct image of the Weil realization of `L`
  along `j`. `WeilComplex.nonempty_derivedLowerShriek_comp_iso` composes compactly supported
  direct images: `Ra_{X!} ∘ Rj_! ≅ Ra_{U!}`. The compactly supported cohomologies are therefore
  isomorphic in every degree.
- `homologyUpperStarIsoCurveCohomologySheaf X U K i`: the `i`-th cohomology of the restriction of
  `K` to `U`, in condensed modules, is the condensed model of `(U.ι)^*ᵃ[ℓ] (𝓗^i K)`, where
  `𝓗^i K` is `curveCohomologySheaf ℓ X.left K i`. Restriction to `U` is exact, and it commutes
  with the equivalence `adicSheafEquivCondensedMod` (`adicUpperStarCompCondensedModIso`).
- `weilRealizationLisseComplexIso X U K i hU`: if `(𝓗^i K)|_U` is lisse, its Weil realization
  `(weilRealization k ℓ (openOver X U)).obj (lisseComplex ℓ U _)` is isomorphic to
  `𝓗^i(j^*(R K))` placed in degree `0`, with `R K` the Weil realization of `K`. The proof applies
  `finiteBaseNativeDescentSingleIso` to `P = j^* K` and to the lisse complex. It then uses
  `weilRealizationUpperStarIso`, the commutation of the Weil realization with restriction.

The local instances `instIsSeparatedLeft`, `instLocallyOfFiniteTypeLeft` and
`instQuasiCompactLeft` turn the hypotheses on `X.hom` into the same hypotheses on the structure
morphism `X.left ↘ Spec (.of k)`, which is `X.hom`. The module
[`CurveLocalizationEulerCharacteristicProof`](CurveLocalizationEulerCharacteristicProof.md)
activates them again with `attribute [local instance]`.

## Sources

The module contains no theorem from the literature. It consists of comparisons between the
models of `ℓ`-adic complexes in the Library, and it is used to prove the dévissage of Raynaud,
Séminaire Bourbaki 286 (1965), §4, printed p. 136
(`raynaud-1965-bourbaki-286-euler-poincare`).

`compactCohomologyDimension_congr` and `compactEulerCharacteristic_congr` express invariance under isomorphism of bounded constructible complexes. The isomorphism of Weil realizations gives linear equivalences in compactly supported cohomology, so all dimensions in the alternating sum agree.
