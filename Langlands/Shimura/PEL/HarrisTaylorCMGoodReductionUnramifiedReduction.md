# Good-reduction unramifiedness of a Harris CM level from smooth proper models

The module `Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionUnramifiedReduction`
proves

```
cmHarrisKottwitzGoodReductionUnramified_of_models
  (hmodels : CMHarrisGoodReductionModelsStatement D C … q ρ existence geometry hRigid U)
  (hspec : SmoothProperModelInertiaStatement.{wS, wR}) :
  CMHarrisKottwitzGoodReductionUnramifiedStatement.{wS, wR} D C … q ρ existence geometry hRigid U
```

for the parameters of `CMHarrisKottwitzGoodReductionUnramifiedStatement` (module
`Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceIdentityInputs`). The two
premises are stated in `Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionModels`
(smooth proper models of the level with extended torsion coefficients) and
`Langlands.Cohomology.EtaleSmoothProperInertia.Statement` (inertia acts trivially
on the cohomology of a variety with such a model); this module proves neither.
The model and the smooth extension of the coefficient sheaf are those of
Kottwitz (1992), §5, first paragraph, printed p. 661, source
`kottwitz-1992-lambda-adic-simple-shimura`; there Kottwitz invokes Deligne for
unramifiedness and purity together. The specialization argument that gives
trivial inertia, without any weight statement, is Milne, *Étale cohomology*
(1980), VI, Corollary 4.2, printed p. 230, source `milne-1980-etale-cohomology`,
as explained in `Langlands/Cohomology/EtaleSmoothProperInertia/Statement.md`.

## Proof

Assume the division hypothesis `hdiv` and `hn`. `hmodels hdiv hn` gives the
finite set `S₀`; the proof uses the same `S₀`. Fix `p ∉ S₀`, a place `v` of `F`
above `p`, a finite place `ℓ ≠ p` of `ℚ`, the derived-category instances, a place
`λ` of `K` above `ℓ` and a degree `i`.

1. The Library theorem `cmHarrisLambdaCohomologyUnramifiedAt_of_stages` (module
   `Langlands.Shimura.PEL.HarrisTaylorCMLambdaCohomology`) reduces
   unramifiedness of `cmHarrisLambdaCohomology … λ i` at `v` to unramifiedness
   at `v` of every torsion stage `r` of
   `cmHarrisGeometricGaloisCohomologyAction … ℓ (harrisCoefficientPrime ℓ) … i`,
   the action of `Gal(F̄/F)` on `H^i(X̄_U, ℒ_r)`.
2. Fix `r` and an inertia element `x : localInertia v`. `IsUnramifiedAt` asks
   that the operator of `σ = localRestriction v ι x` be the identity, with `ι`
   Mathlib's chosen closure embedding. After `ext1` (equality in `End`), the
   theorem `cmHarrisGeometricGaloisCohomologyAction_obj_ρ`, used through
   `Eq.trans`, identifies this operator with
   `cohomologyPullbackWithCoefficients (g σ) R i α`, where
   `g σ = (cmGeometricGaloisMap … σ).app U` and `α` is the coefficient
   comparison at stage `r`; `cmHarrisGeometricCoefficientGaloisIso_hom_app`
   identifies `α` with the canonical comparison
   `cmGeometricGaloisInverseImageIso … σ` applied to `ℒ_r`. That comparison is,
   by definition, `inverseImageComp R π (g σ)` followed by `inverseImageCongr R`
   of `g σ ≫ π = π`, the coefficient map in `SmoothProperModelInertiaStatement`;
   Lean accepts it by unfolding.
3. `hmodels` at `p, v, ℓ, r` gives `𝒳`, `f`, `j`, `𝓜` and `N` with `f` smooth and
   proper, `S_U` the generic fibre, `𝓜` finite locally constant, `N • 𝟙 𝓜 = 0`,
   `N ∉ v` and `j⁻¹ 𝓜 ≅ ℒ_r`. The goal is `hspec` applied to these data and to
   - `s = ` the structure map of the represented level `S_U ⟶ Spec F`;
   - `π = (cmGeometricProjection …).app U` and
     `s̄ = ((cmGeometricOverTower …).obj U).hom`, a pullback square by
     `cmGeometricSchemeTower_isPullback`;
   - `g σ = (cmGeometricGaloisMap … σ).app U`, with
     `cmGeometricGaloisMap_app_projection` (`g σ ≫ π = π`) and
     `cmGeometricGaloisMap_app_structure` (`g σ` lies over `Spec σ`, the map
     `cmGeometricGaloisBaseMap σ`);
   - `R = HarrisCoefficientIntegers K ℓ`, `M = ℒ_r`, the degree `i` and the
     inertia element `x`.

The module sets the options `backward.isDefEq.respectTransparency false`,
`backward.isDefEq.respectTransparency.types false` and
`backward.defeqAttrib.useBackward true`, as the imported Harris modules do, so
that the rewriting in step 2 elaborates.
