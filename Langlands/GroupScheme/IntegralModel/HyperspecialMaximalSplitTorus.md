# A maximal split torus of a model with connected reductive special fibre

Module `Langlands.GroupScheme.IntegralModel.HyperspecialMaximalSplitTorus` contains one theorem.

## Statement

`Langlands.GroupScheme.IntegralModel.exists_maximalSplitTorus_of_reductive_localField`. Let `F`
be a nonarchimedean local field, `G` a connected reductive group over `F` (`hG`) and
`M : IntegralModel ↥𝒪[F] F G` a model whose special fibre
`(GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group` is connected reductive
(`hM`). Then there are a commutative group scheme `S` over `𝒪[F]` and a homomorphism
`jS : S.toGrp ⟶ M.group` such that

- `S` is a split torus (`IsSplitTorus S.toGrp`) and `jS` is a closed subgroup;
- the special fibre of `jS` is a maximal split torus of the special fibre of `M`;
- `M.genericTorusMap S jS` is a maximal split torus of `G`.

This is the first conjunct of
`Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningStatement` and of
`HyperspecialTorusInversionStatement`.

## Proof

The proof applies Bruhat–Tits theory over the maximal unramified extension
`K = inertiaFixedField F`, through theorems the Library proves.

1. `exists_maximalSplitTorus` gives a maximal split torus `S₁` of `G`, and
   `specialTorusExistence` a closed `F`-subgroup `iT : T → G` containing it whose base change to
   `K` is a maximal split torus.
2. `UnramifiedBuildingDescent.exists_omegaCompatible`, with the quasi-splitness theorem
   `unramifiedQuasiSplit_of_henselianDiscrete henselianDiscreteQuasiSplit` and
   `quasiSplitIntegerApartmentExistence`, gives a valuation apartment class `D` of `T_K` with its
   centralizer datum `C` and V6 compatibility; `MaximalUnramified.galoisStable_of_isOmegaCompatible`
   shows that `D` is stable under `Aut(K/F)`.
3. `unramifiedSpecialStabilizer`, applied to the building datum
   `UnramifiedBuildingDescent.buildingData iT hGK hiT D C h6`, gives a special point `x` whose
   norm-one stabilizer is the image of the integral points of `M.baseChangeUnramified`, and which
   is the only point fixed by that image.
4. The point `x` is fixed by the coefficient action `KPApartmentData.galoisQuotientAction`: the
   integral image is stable under `rationalConjugate` (lemma
   `mem_baseChangeUnramified_integralPoints_rationalConjugate_iff`), so by
   `galoisQuotientAction_smul_eq_iff` the translate of `x` is again fixed by the integral image,
   and uniqueness applies.
5. `unramifiedFixedPointSplitTorus` gives a maximal split torus `iS' : S' → G` whose unramified
   units fix `x`. The fixer of `x` meets the character-valuation kernel inside the norm-one
   stabilizer, which is the integral image, so `integralSplitTorusOfUnitFixedSubset` (with the
   singleton `{x}`) gives a split torus `S` over `𝒪[F]` with a closed inclusion into `M.group`
   whose generic fibre is `S'` through an isomorphism. Hence the generic fibre is a maximal split
   torus (`IsMaximalSplitTorus.iso_comp`).
6. The model is reductive (`isReductive_of_reductive_localField`), `𝒪[F]` is Henselian
   (`henselianLocalRing_integer`), and `isMaximalSplitTorus_residue_of_generic` turns generic
   maximality of the closed split torus into maximality on the special fibre.

The module is a derived assembly of these Library results and adds no axiom.
