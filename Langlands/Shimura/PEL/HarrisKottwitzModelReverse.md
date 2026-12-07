# Reverse coefficient maps over models

The trace half of a Hecke operator on the torsion cohomology of Harris's CM tower uses a
reverse coefficient map on the geometric generic fibre, `cmHarrisGeometricReverseMap` of
[HarrisTaylorCMNormalReverseGeometric](HarrisTaylorCMNormalReverseGeometric.md). The
specialization theorem `cmHarrisNormalStageTrace_specialization` of
[HarrisKottwitzTraceSpecialization](HarrisKottwitzTraceSpecialization.md) needs a map of
model coefficients `δ : 𝓜V_k ⟶ Ψ^* 𝓜U_k` whose restriction to geometric generic fibres is that
reverse map (its hypothesis `hδ`). This module defines such a `δ`, `cmHarrisModelReverseMap`,
and proves that it satisfies `hδ` (`cmHarrisModelReverseMap_geometric`). It first proves a
general coherence statement that reduces `hδ` to an identity on the generic fibre of the model
(`geometricModelReverse_coefficients`).

## General results (namespace `Langlands.Shimura.PEL.HarrisKottwitz`)

All schemes lie in one universe `u`, and `R` is a commutative ring in that universe.

- `projectionInverseImageIso_hom_inv_congr f₁ f₂ g₁ g₂ e w₁ w₂ w₁' w₂' M`. Let
  `f₁ : Y₁ ⟶ X`, `f₂ : Y₂ ⟶ X`, `g₁ : Z ⟶ Y₁`, `g₂ : Z ⟶ Y₂`, and let `h`, `h'` be morphisms
  `Z ⟶ X` with `e : h = h'`. Let `w₁ : g₁ ≫ f₁ = h`, `w₂ : g₂ ≫ f₂ = h`,
  `w₁' : g₁ ≫ f₁ = h'` and `w₂' : g₂ ≫ f₂ = h'`. Then for a sheaf `M` of `R`-modules on `X`,
  the composite of the inverse-image comparisons
  `projectionInverseImageIso R f₁ h g₁ w₁` (forward) and
  `projectionInverseImageIso R f₂ h g₂ w₂` (inverse), evaluated at `M`, equals the same
  composite through `h'`. The proof substitutes `e`.

### The reverse coherence

The setting has three layers of schemes:

- models `Ψ : MV ⟶ MU`;
- generic fibres `T : UV ⟶ UU` with maps `jV : UV ⟶ MV` and `jU : UU ⟶ MU`, and
  `hA : jV ≫ Ψ = T ≫ jU`;
- geometric fibres `T̄ : VV ⟶ VU` with maps `πV : VV ⟶ UV` and `πU : VU ⟶ UU`, and
  `hT : πV ≫ T = T̄ ≫ πU`.

There are sheaves of `R`-modules `𝓜V` on `MV`, `𝓜U` on `MU`, `SV` on `UV` and `SU` on `UU`.
There are isomorphisms `eV : jV^* 𝓜V ≅ SV` and `eU : jU^* 𝓜U ≅ SU`, a generic reverse map
`r : SV ⟶ T^* SU` and a model map `δ : 𝓜V ⟶ Ψ^* 𝓜U`. `geometricModelComparison π j e` is
the isomorphism `π^* S ≅ (π ≫ j)^* 𝓜` of
[HarrisKottwitzGeometricModelTransition](HarrisKottwitzGeometricModelTransition.md), and
`squareInverseImageIso` is the comparison of inverse images along a commutative square of
[EtaleInverseImageTrivialFactors](../../Geometry/EtaleInverseImageTrivialFactors.md).

- `modelGenericReverse hA eV eU r` (definition). The map `jV^* 𝓜V ⟶ jV^* Ψ^* 𝓜U` given by
  `eV.hom`, then `r`, then `T^* eU.inv`, then the comparisons
  `T^* jU^* 𝓜U ≅ (T ≫ jU)^* 𝓜U ≅ jV^* Ψ^* 𝓜U`. These comparisons are
  `projectionInverseImageIso R jU (T ≫ jU) T rfl` forward and
  `projectionInverseImageIso R Ψ (T ≫ jU) jV hA` inverse.
- `geometricModelReverse_coefficients hA hT eV eU r δ e hw hδ`. Let `π' : VV ⟶ VU` with
  `e : T̄ = π'`, and let `hw : (πV ≫ jV) ≫ Ψ = π' ≫ πU ≫ jU`. Assume
  `hδ : jV^* δ = modelGenericReverse hA eV eU r`. Then:

  `πV^* r ≫ (squareInverseImageIso R πU πV T T̄ hT SU).inv ≫ T̄^* (geometricModelComparison πU jU eU).hom ≫ (inverseImageCongr R e).hom`

  equals

  `(geometricModelComparison πV jV eV).hom ≫ (πV ≫ jV)^* δ ≫ (squareInverseImageIso R (πU ≫ jU) (πV ≫ jV) Ψ π' hw 𝓜U).inv`.

  The proof first substitutes `e`. Three steps follow:
  - The naturality of the inverse-image comparison in `δ` writes `(πV ≫ jV)^* δ` as
    `πV^* jV^* δ` between comparison isomorphisms.
  - The naturality of the square comparison (`squareInverseImageMap_naturality` of
    [EtaleCoefficientDiagramPullback](../../Geometry/EtaleCoefficientDiagramPullback.md)) moves
    `eU.inv` past the inverse square comparison.
  - `squareInverseImageMap_eq_model` of
    [HarrisKottwitzGeometricModelTransition](HarrisKottwitzGeometricModelTransition.md),
    with `projectionInverseImageIso_hom_inv_congr`, identifies the square comparison of the
    generic square, read through the model, with the square comparison of the composite
    square.

  Substituting `hδ`, unfolding `modelGenericReverse` and cancelling `eV` gives the identity.

## The Harris model reverse map (namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`)

The setting is that of
[HarrisKottwitzTraceSpecialization](HarrisKottwitzTraceSpecialization.md). The data are:

- the Harris data `D` and charts `C`;
- the representability statement `q` and the PEL statements it depends on;
- a finite place `v` of `F`;
- a representation `ρ`;
- a finite place `ℓ` of `ℚ`, with coefficients in `HarrisCoefficientIntegers K ℓ`;
- `existence`, `geometry` and the rigidity `hRigid`.

`[Module.Finite ℚ A]` is assumed.

The first three declarations take:

- levels `V ≤ U` (`hVU`);
- `e : ℕ` and `he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e`;
- a stage `k : ℕᵒᵖ`;
- coefficient models `MU`, `MV` of the coefficient systems of `U` and `V` at `v`;
- `Ψ : MV.model.left ⟶ MU.model.left` with
  `hΨg : MV.genericInclusion ≫ Ψ = T ≫ MU.genericInclusion`, where `T` is the tower map
  `(cmSchemeTower …).map (smallCMInclusion D hVU)` of the inclusion.

The declarations are:

- `cmHarrisModelGenericReverse U V hVU e he k MU MV Ψ hΨg` (definition). The map
  `modelGenericReverse hΨg (MV.genericComparison.app k) (MU.genericComparison.app k) r` from
  `MV.genericInclusion^* 𝓜V_k` to `MV.genericInclusion^* Ψ^* 𝓜U_k`. Here `𝓜V_k`, `𝓜U_k` are
  the stage-`k` model coefficients `MV.coefficients.obj k`, `MU.coefficients.obj k`. The map
  `r` is the reverse transport map `cmHarrisReverseSheafMap … hVU e e he k.unop T` followed by
  the inverse of `inverseImageIsoRestriction T`, as in the definition of
  `cmHarrisGeometricReverseMap`. It is formed under the étaleness instance
  `cmSchemeTower_map_inclusion_etale` of `T`.
- `cmHarrisModelReverseMap U V hVU e he k MU MV Ψ hΨg` (definition). A map
  `δ : 𝓜V_k ⟶ Ψ^* 𝓜U_k` whose restriction along `MV.genericInclusion` is
  `cmHarrisModelGenericReverse`, chosen as follows. The sheaf `Ψ^* 𝓜U_k` is finite locally
  constant (`IsFiniteLocallyConstantEtaleSheaf.inverseImage`). The generic fibre of `MV` is the
  pullback of the generic point of the trait (`cmHarrisCoefficientModel_traitPullback`). By
  `inverseImage_map_bijective_of_smoothTrait` of
  [HarrisKottwitzCoefficientExtension](HarrisKottwitzCoefficientExtension.md), restriction along
  `MV.genericInclusion` is therefore surjective on maps into `Ψ^* 𝓜U_k`.
- `inverseImage_cmHarrisModelReverseMap U V hVU e he k MU MV Ψ hΨg`: the restriction of
  `cmHarrisModelReverseMap` along `MV.genericInclusion` is `cmHarrisModelGenericReverse`.
- `cmHarrisModelReverseMap_geometric U V hVU e he k MU MV Ψ hΨ hΨg φ hφ hjφ`. Besides the data
  above, it assumes:
  - `V` normal in `U`;
  - `Ψ` étale and finite, with `hΨ : Ψ ≫ MU.model.hom = MV.model.hom`;
  - endomorphisms `φ γ` of `MV.model.left` for `γ ∈ U / V`, with `hφ : φ γ ≫ Ψ = Ψ`;
  - `hjφ`: `φ` restricts on the generic fibre to the deck transformations.

  The conclusion is the hypothesis `hδ` of `cmHarrisNormalStageTrace_specialization`, in the
  same form, for `δ = cmHarrisModelReverseMap U V hVU e he k MU MV Ψ hΨg`. It is stated under
  the instance `cmSchemeTower_map_inclusion_etale`:

  `cmHarrisGeometricReverseMap … hVU e e he k.unop ≫ T̄^* (geometricModelComparison πU MU.genericInclusion (MU.genericComparison.app k)).hom ≫ (inverseImageCongr eπ).hom`

  equals

  `(geometricModelComparison πV MV.genericInclusion (MV.genericComparison.app k)).hom ≫ squareReverse (cmHarrisModelNormalTorsor …) (normalTorsor U V hVU) δ`.

  Here `T̄` is the geometric tower map of the inclusion, and
  `eπ : T̄ = proj (normalTorsor U V hVU)`. The proof unfolds `cmHarrisGeometricReverseMap` and
  `squareReverse` and reassociates the composite. It then applies
  `geometricModelReverse_coefficients` with:
  - `hT` the projection square `diagramProjection_square`;
  - `hw` the square `cmHarrisModelNormal_geometricSquare`;
  - `hδ` the lemma `inverseImage_cmHarrisModelReverseMap`.

## Origin

Kottwitz (Invent. Math. 108 (1992), §5, p. 661) computes the Lefschetz number of a Hecke
operator composed with a power of Frobenius on the special fibre of the integral model. That
computation needs the Hecke correspondence and its coefficient map to extend from the generic
fibre to the model. This module supplies the coefficient part for the trace half: the reverse
coefficient map extends to the smooth model, because maps into a finite locally constant sheaf
on a smooth scheme over a discrete valuation ring lift from the generic fibre.
