# Smooth proper models of a Harris CM level with extended torsion coefficients

The module `Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionModels` states one
proposition, `CMHarrisGoodReductionModelsStatement`. It proves nothing.

## Parameters

The binders are those of `CMHarrisKottwitzGoodReductionUnramifiedStatement`
(module `Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceIdentityInputs`), in
the same order: the unitary data `D : CentralSimpleUnitaryData E F A n`, the
signature charts `C`, the named premises `preservation`, …, `htor`, the
representability premise `q`, `[Module.Finite ℚ A]`, the coefficient field `K`,
the representation `ρ` of `D.rationalInvolution.baseChange K` on `W`, the
premises `existence` and `geometry`, coarse rigidity `hRigid` at every small
level, and a small level `U : SmallCMLevel D`.

Write `S_U ⟶ Spec F` for the represented CM level at `U` with its structure
map, `(representedCMOverTower … (chosenCMLevelRepresentation … q)).obj U`; its
underlying scheme is `(cmSchemeTower … q).obj U`. For a finite place `ℓ` of `ℚ`
write `R_ℓ = HarrisCoefficientIntegers K ℓ = ∏_{λ | ℓ} O_{K,λ}` and `ℒ_r` for the
`r`-th stage of `cmHarrisCoefficientSystem … q U ρ ℓ (harrisCoefficientPrime ℓ) …`,
Harris's coefficient system on `S_U` with coefficients modulo the powers of the
coefficient prime of `ℓ`. These are the stages whose cohomology defines
`cmHarrisLambdaCohomology`.

## The statement

Assume the division hypothesis on `A` (every nonzero element is a unit) and
`3 ≤ n` or a chart index other than `C.distinguished`. Then there is a finite
set `S₀` of finite places of `ℚ` such that for every place `p ∉ S₀`, every place
`v` of `F` above `p` (`v : FinitePlacesAbove F p`), every finite place `ℓ ≠ p` of
`ℚ` and every exponent `r : ℕᵒᵖ` there are

- a scheme `𝒳` with a smooth proper morphism `f : 𝒳 ⟶ Spec O_(v)`, where
  `O_(v) = CMIntegralTraitRing v` is the localization of the integers of `F` at
  `v` (`v.valuationSubringAtPrime F`, module
  `Langlands.Shimura.PEL.HarrisTaylorCMTameIntegralTower`);
- a morphism `j : S_U ⟶ 𝒳` making `S_U` the generic fibre: the square formed
  by `j`, `S_U ⟶ Spec F`, `f` and `cmIntegralTraitGenericMap v` is a pullback;
- an étale sheaf `𝓜` of `R_ℓ`-modules on `𝒳` with
  `IsFiniteLocallyConstantEtaleSheaf 𝓜`, and a natural number `N` with
  `N • 𝟙 𝓜 = 0` and `(N : 𝓞 F) ∉ v`;
- an isomorphism `j⁻¹ 𝓜 ≅ ℒ_r`.

The set `S₀` depends on the level `U` and the data, not on `ℓ` or `r`. The
model, `𝓜` and `N` may depend on `ℓ` and `r`; no compatibility between the
models for different `ℓ` or `r`, and no compatibility of the sheaves `𝓜` with the
transitions of the coefficient system, is required.

## Source

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §5, first paragraph, printed p. 661,
source `kottwitz-1992-lambda-adic-simple-shimura`: for `p, v, λ` as in §1, with
`λ` over a rational prime other than `p`, `S_K` extends naturally to a smooth
projective scheme over the localization of `O_E` at `v`, and the λ-adic sheaf
attached to the coefficient system extends naturally to a smooth sheaf on this
scheme. In §1 (printed pp. 655–656) `p` ranges over the primes outside a finite
set `S_bad` such that `G` is quasi-split over `ℚ_p` and split over an
unramified extension and `K = K^p K_p` with `K_p` hyperspecial (a third
condition there concerns the Hecke function `f^∞` and plays no role here); the
set `S_bad` depends on the level and the data, not on `λ`, which gives `S₀`. The
model and its sheaves come from the PEL moduli problem and its `ℓ`-adic sheaves
in Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer.
Math. Soc. 5 (1992), §§5–6, printed pp. 389–393, source
`kottwitz-1992-points-shimura-finite-fields`.

The proposition is the torsion-stage form of this input, for the Library's
levels:

- A smooth `λ`-adic sheaf restricts at each torsion stage to a finite locally
  constant sheaf killed by a power of `ℓ`, which lies outside `v` since
  `ℓ ≠ p`.
- "Projective" is weakened to "proper".
- The generic fibre is required to be the Library's level `S_U` through a
  pullback square, so any model whose generic fibre is isomorphic to `S_U` over
  `F` serves.
- Kottwitz's schemes and models live over the reflex field `E` and the
  localization of `O_E` at a place of `E`; the Library's levels are schemes over
  `F` and `v` is a place of `F`. Models over the localization of the integers of
  a subfield of `F` give models over `O_(v)` by base change along the
  localization map, since smoothness and properness are stable under base
  change.

The proposition concerns the represented Harris level `S_U` and its torsion
system `ℒ`. Applying Kottwitz's construction to these objects requires an
identification of the generic fibre of his model with `S_U` and of his torsion
coefficient sheaves with the stages `ℒ_r`. A direct construction of the models
and coefficient extensions for the Harris moduli problem also supplies the
required data.

## Use

`Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionUnramifiedReduction` derives
`CMHarrisKottwitzGoodReductionUnramifiedStatement` from this proposition and
`SmoothProperModelInertiaStatement`.
