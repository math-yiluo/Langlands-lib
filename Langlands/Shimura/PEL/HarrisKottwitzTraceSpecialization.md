# Specialization of the trace of a normal inclusion of Harris levels

The trace half of a Hecke operator on the torsion cohomology of Harris's CM tower is the trace
`cmHarrisNormalStageTrace` of
[HarrisTaylorCMNormalStageTrace](HarrisTaylorCMNormalStageTrace.md) along the étale torsor of
a normal inclusion `V ≤ U` of levels. This module carries that trace, under the specialization
isomorphisms at a finite place `v`, to a trace along a torsor of geometric special fibres. It
first proves a general statement for any finite geometric torsor over a smooth proper model
(`placeSpecialization_stageTrace`), then applies it to the model torsor of
[HarrisKottwitzModelNormalTorsor](HarrisKottwitzModelNormalTorsor.md)
(`cmHarrisNormalStageTrace_specialization`). Both identities hold after multiplication by the
order `|Γ|` of the group (see "Why the factor `|Γ|`" below).

The pullback half of the Hecke operator is treated in the same module by
`cmHarrisPullback_specialization`.

## General lemmas (namespace `Langlands.Shimura.PEL.HarrisKottwitz`)

- `modelMixedPullback_eq a n g hg`. Let `Φ : Y ⟶ X`, `a : Φ^* 𝓕 ⟶ 𝓖`, `p : X₁ ⟶ X`,
  `q : Y₁ ⟶ Y` and `g : Y₁ ⟶ X₁` with `hg : g ≫ p = q ≫ Φ`. Assume derived categories of
  sheaves of `R`-modules on `X₁` and `Y₁` and of `R`-modules. Then the mixed pullback
  `modelMixedPullback a n g hg` of
  [HarrisKottwitzPlaceModelNaturality](HarrisKottwitzPlaceModelNaturality.md) equals
  `cohomologyPullbackWithCoefficients g R n` with coefficient map the square comparison
  `squareInverseImageMap R p q Φ g hg.symm 𝓕` followed by `q^* a`. The proof compares the
  triangle comparisons with `projectionInverseImageIso_congr_comp`.
- `nsmul_comp_eq_of_intertwining`. This is a statement about a preadditive category. Let
  `res : HU ⟶ HV` and `T : HV ⟶ HU` with `res ≫ T = N • 𝟙`. Let `sU : HU ≅ SU` and
  `sV : HV ≅ SV` be isomorphisms, and `resS : SU ⟶ SV`, `TS : SV ⟶ SU` maps with
  `res ≫ sV.hom = sU.hom ≫ resS` and `(T ≫ res) ≫ sV.hom = sV.hom ≫ TS ≫ resS`. Then
  `N • (T ≫ sU.hom) = N • (sV.hom ≫ TS)`. The proof writes `N • T` as `T ≫ res ≫ T` and
  transports `T ≫ res` through the isomorphisms.
- `inverseImage_nsmul_id_eq_zero f hN`. If `N • 𝟙 𝓕 = 0`, then `N • 𝟙 (f^* 𝓕) = 0`.

### Traces with reverse coefficient maps

The setting is that of
[EtaleTorsorStageTraceSquare](../../Geometry/EtaleTorsorStageTraceSquare.md):

- `Q : Action X.Etale Γ` and `P : Action Z.Etale Γ` with `Γ` finite;
- `f : Z ⟶ X` and `w : P.V.left ⟶ Q.V.left` with `hw : w ≫ proj Q = proj P ≫ f`;
- `hP : IsFiniteGeometricTorsor Z P`;
- the trace `stageTrace` of [EtaleTorsorStageTrace](../../Geometry/EtaleTorsorStageTrace.md)
  and the reverse coefficient map `squareReverse Q P R hw δ` induced by
  `δ : 𝓖 ⟶ (proj Q)^* 𝓕`.

The results are:

- `stageTrace_squareReverse Q P R hw hP n δ`: the trace with `squareReverse Q P R hw δ` is the
  cohomology of `w^* δ` followed by the trace with `squareReverse Q P R hw (𝟙 _)`.
- `stageTrace_naturality P R hP n e c d δ δ' h`: the trace is natural in the coefficients. Let
  `π` be a map with `e : π = proj P`. Let `c : F ⟶ F'` be a map of sheaves on `Z` and
  `d : G ⟶ G'` a map of sheaves on `P.V.left`. Let `δ : G ⟶ π^* F` and
  `δ' : G' ⟶ (proj P)^* F'` be reverse coefficient maps with
  `h : δ ≫ π^* c ≫ (inverseImageCongr R e).hom.app F' = d ≫ δ'`. Then
  `stageTrace … e F δ ≫ H^n(c) = H^n(d) ≫ stageTrace … rfl F' δ'`. The proof applies the
  naturality of `inverseImageTrace`.

### Torsors over a place model

Let `F` be a number field, `v` a finite place, and `O` the valuation subring at `v`. Let
`fX : X ⟶ Spec O` be a model and `Q : Action X.Etale Γ` an étale `Γ`-scheme over `X`, with
`fQ : Q.V.left ⟶ Spec O` and `hY : Q.V.hom ≫ fX = fQ`. `placeSpecialAction v fX Q fQ hY` (of
[HarrisKottwitzPlaceSpecialTorsor](HarrisKottwitzPlaceSpecialTorsor.md)) is the induced action
on geometric special fibres. Write `pˢ_X` and `pˢ_Q` for the projections
`placeGeometricSpecialProjection` of the geometric special fibres.

- `placeSpecialAction_square`: `pˢ_Q ≫ proj Q = proj (placeSpecialAction …) ≫ pˢ_X`.
- `placeSpecialAction_deck_square γ`: the deck transformations of the special action lie over
  those of `Q`.
- The instance `placeSpecialAction_hasDerivedCategory` transfers a derived category of
  sheaves on the geometric special fibre of `fQ` to the total scheme of the special action.
  The two schemes are the same.

The two specialization theorems assume, besides the data above:

- `Γ` finite, `fX` and `fQ` smooth and proper;
- a geometric generic fibre `X̄` of `X`: `sqX : IsPullback pbarX sbarX fX
  (placeGeometricGenericPoint v)`;
- a `Γ`-scheme `P` over `X̄` whose total scheme is the geometric generic fibre of `Q.V.left`:
  `sqY : IsPullback pbarY sbarY fQ (placeGeometricGenericPoint v)`;
- `hw : pbarY ≫ proj Q = proj P ≫ pbarX` and `hs : proj P ≫ sbarX = sbarY`;
- `hσ : ∀ γ, deck P γ ≫ pbarY = pbarY ≫ deck Q γ` and `hsσ : ∀ γ, deck P γ ≫ sbarY = sbarY`;
- derived categories of sheaves of `R`-modules on `X̄`, `P.V.left`, the strict models, the
  completed generic fibres and the geometric special fibres of `fX` and `fQ`, and of
  `R`-modules;
- `hP : IsFiniteGeometricTorsor X̄ P` and `hQ : IsFiniteGeometricTorsor X Q`;
- a sheaf `𝓕` on `X` that is finite locally constant (`h𝓕`) and killed by `N` (`hN`), where
  `hN₀ : N ≠ 0` and `hNO : IsUnit (N : O)`.

The theorems are:

- `placeSpecialization_stageTrace_pullbackCoefficient … n`: with the specialization
  isomorphisms `placeGeometricSpecializationIso` of `𝓕` on `X` and of `(proj Q)^* 𝓕` on
  `Q.V.left`,
  `|Γ| • (stageTrace P … (squareReverse Q P R hw (𝟙 _)) ≫ sp_X) =
  |Γ| • (sp_Q ≫ stageTrace (placeSpecialAction …) … (squareReverse … (𝟙 _)))`.
- `placeSpecialization_stageTrace … hN'₀ hN'O h𝓖 hN' n δ`: the same identity with the reverse
  coefficient map induced by any `δ : 𝓖 ⟶ (proj Q)^* 𝓕`. Here `𝓖` is a sheaf on `Q.V.left`
  that is finite locally constant and killed by `N'`, with `hN'₀ : N' ≠ 0` and
  `hN'O : IsUnit (N' : O)`. The specialization isomorphism on the right is that of `𝓖`.

**Proof.** `pullback_stageTrace_square` of
[EtaleTorsorStageTraceSquare](../../Geometry/EtaleTorsorStageTraceSquare.md) gives
`res ≫ T = |Γ| • 𝟙`, where `res` is pullback along `proj P` and `T` the trace.
`stageTrace_pullback_square` gives `T ≫ res = ∑_γ (deck P γ)^*`, and likewise on the special
fibre. The specialization isomorphisms are natural for maps of models:
`placeGeometricSpecializationIso_modelNaturality` of
[HarrisKottwitzPlaceModelNaturality](HarrisKottwitzPlaceModelNaturality.md),
applied to `proj Q` and to each `deck Q γ`, with `modelMixedPullback_eq`. They therefore carry
`res` to the special pullback and each `(deck P γ)^*` to the special one.
`nsmul_comp_eq_of_intertwining` then gives the first theorem. The second follows from the
first by `stageTrace_squareReverse` and by the naturality of the specialization isomorphism in
the coefficients (`placeGeometricSpecializationIso_naturality` of
[HarrisKottwitzPlaceSpecializationNaturality](HarrisKottwitzPlaceSpecializationNaturality.md)).

**Why the factor `|Γ|`.** The argument identifies the trace only through `res ≫ T = |Γ|` and
`T ≫ res = ∑_γ (deck P γ)^*`. These determine `T` up to maps killed by `|Γ|`, so the theorems
state the identity after multiplication by `|Γ|`. When `|Γ|` is invertible on the cohomology,
for instance after inverting `ℓ` in the `ℓ`-adic limit, the traces themselves correspond.

## The Harris tower (namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`)

The variables are those of
[HarrisKottwitzStageSpecialization](HarrisKottwitzStageSpecialization.md):

- the unitary datum `D` and the signature charts `C`, the pullback, tensor, Picard, duality,
  polarization and Weil-transition statements, the adelic comparison `h`, the torsion
  statement `htor` and the representability statement `q`;
- a finite place `v` of `F`, and `[Module.Finite ℚ A]`;
- a number field `K`, an algebraic representation `ρ` on a finite-dimensional `K`-vector
  space `W`, and a finite place `ℓ` of `ℚ`;
- the relative dual scheme statements `existence` and `geometry`, and coarse rigidity
  `hRigid`.

The coefficients are `R = HarrisCoefficientIntegers K ℓ`. `X̄_U` is the geometric level of `U`,
`π_U : X̄_U ⟶ X_U` its projection, and `MU`, `MV` are coefficient models
(`CMHarrisCoefficientModel`) of the levels `U` and `V` at `v`, with generic inclusions `ι_U`,
`ι_V`. The smoothness and properness of the models are local instances.

### The generic torsor over the model torsor

Let `V ≤ U` (`hVU`). Let `Ψ : MV.model.left ⟶ MU.model.left` with
`hΨg : ι_V ≫ Ψ = (schemes).map (smallCMInclusion D hVU) ≫ ι_U`. The geometric torsor of the
normal inclusion is `cmGeometricNormalEtaleAction_of_dominantCriterion`.

- `cmHarrisModelNormal_geometricSquare`:
  `((π_V) ≫ ι_V) ≫ Ψ = X̄(V ≤ U) ≫ (π_U) ≫ ι_U`, where `X̄(V ≤ U)` is the map of geometric
  levels.
- `cmGeometricSchemeTower_map_inclusion_over`: `X̄(V ≤ U)` lies over the geometric generic
  point.

Assume further that `V` is normal in `U`. Let `φ γ` be endomorphisms of `MV.model.left` for
`γ ∈ U / V`, with `hjφ : ι_V ≫ φ [g] = (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ ι_V`
for every `g ∈ U`.

- `cmHarrisModelNormal_geometricDeckSquare … γ`: the deck transformation of `γ` on the geometric
  torsor lies over `φ γ`.
- `cmGeometricNormalDeck_over … γ`: the deck transformations lie over the geometric generic
  point.

### Specialization of pullbacks and traces

This part assumes a derived category of sheaves of `R`-modules on every `X̄_U`, of universe
`wS`, and one of `R`-modules, of universe `wR`. The other derived categories are the standard
ones. `eStage U MU degree` is the specialization isomorphism
`cmHarrisCohomologySpecializationNatIso` of
[HarrisKottwitzAdicSpecialization](HarrisKottwitzAdicSpecialization.md).

- `cmHarrisPullback_specialization degree k MU MV T Tbar hT hΦs Φ hΦ hA τ a ha`. Let
  `T : X_U ⟶ X_V` be a map of level schemes and `Tbar : X̄_U ⟶ X̄_V` a lift with
  `hT : π_U ≫ T = Tbar ≫ π_V`, lying over the geometric generic point (`hΦs`). Let
  `τ : T^* 𝓢V_k ⟶ 𝓢U_k` be a map of stage-`k` coefficient sheaves. Let
  `Φ : MU.model.left ⟶ MV.model.left` be a map over the trait (`hΦ`) restricting to `T` on
  generic fibres (`hA`), and `a : Φ^* 𝓜V_k ⟶ 𝓜U_k` a map restricting to `τ` through the
  generic comparisons (`ha`). Then cohomological pullback along `Tbar` with coefficient map
  `τ`, followed by `eStage U MU degree`, equals `eStage V MV degree` followed by the special
  stage map `cmHarrisSpecialStageMap … MU MV Φ hΦ k a degree` of
  [HarrisKottwitzStageSpecialization](HarrisKottwitzStageSpecialization.md). The proof
  combines `geometricModelTransition_cohomology` with
  `placeGeometricSpecializationIso_modelNaturality`.
- `cmHarrisSpecialNormalStageTrace degree U V hVU k MU MV Ψ hΨ hΨg φ hφ hjφ δ` (definition).
  It assumes `V` normal in `U` with `U / V` finite, `Ψ` finite étale with
  `hΨ : Ψ ≫ MU.model.hom = MV.model.hom`, `hΨg` and `hjφ` as above, `hφ : φ γ ≫ Ψ = Ψ`, and
  `δ : 𝓜V_k ⟶ Ψ^* 𝓜U_k`. It is the trace
  `H^d(X̄ˢ_V, (pˢ_V)^* 𝓜V_k) ⟶ H^d(X̄ˢ_U, (pˢ_U)^* 𝓜U_k)` along the special torsor
  `cmHarrisSpecialNormalTorsor` of
  [HarrisKottwitzModelNormalTorsor](HarrisKottwitzModelNormalTorsor.md), with the reverse
  coefficient map `squareReverse` induced by `δ`. Here `X̄ˢ` denotes the geometric special
  fibres of the models.
- `cmHarrisNormalStageTrace_specialization degree U V hVU e he k MU MV Ψ hΨ hΨg φ hφ hjφ δ hδ`.
  The data are those of the definition, together with an admissible exponent `e`, `he`. The
  hypothesis `hδ` says that `δ` restricts on geometric generic fibres to the geometric reverse
  coefficient map of the inclusion. Precisely, the following two maps from the stage-`k`
  coefficients on `X̄_V` to `X̄(V ≤ U)^* (π_U ≫ ι_U)^* 𝓜U_k` are equal:
  - `cmHarrisGeometricReverseMap … hVU e e he k`, followed by the pullback of the generic
    comparison `geometricModelComparison π_U ι_U (MU.genericComparison.app k)` and the
    identification of the tower map with the projection of the torsor;
  - the generic comparison of `MV` at `k`, followed by
    `squareReverse (model torsor) (geometric torsor) R (cmHarrisModelNormal_geometricSquare …) δ`.

  The theorem then states
  `|U / V| • (cmHarrisNormalStageTrace … U V hVU e he degree k ≫ (eStage U MU degree).hom.app k)
  = |U / V| • ((eStage V MV degree).hom.app k ≫ cmHarrisSpecialNormalStageTrace … δ)`.

  **Proof.** `stageTrace_naturality`, applied with `hδ`, moves the generic comparisons across
  the trace. `placeSpecialization_stageTrace` is applied to the model torsor
  `cmHarrisModelNormalTorsor` (a finite geometric torsor by
  `cmHarrisModelNormalTorsor_isFiniteGeometricTorsor`) over the smooth proper model of `U`.
  Its other inputs are the geometric torsor of the inclusion, the geometric pullback squares
  `cmHarrisCoefficientModel_geometricPullback` of both models, and the four square lemmas
  above. The annihilator and local constancy facts of the model coefficients supply the
  hypotheses on `𝓕` and `𝓖`. The two are combined after unfolding
  `cmHarrisCohomologySpecializationNatIso_hom_app`.

## Provenance

The module is derived. The specialization isomorphisms are those of smooth proper base change
in the Library (`placeGeometricSpecializationIso`). The trace and its relations to pullback are
those of [EtaleTorsorStageTraceSquare](../../Geometry/EtaleTorsorStageTraceSquare.md).
In R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §5, printed p. 661, the trace of a Hecke operator composed
with a Frobenius power is computed on the special fibre of the smooth projective model of the
Shimura variety. This uses the compatibility of the Hecke operators with the specialization of
the cohomology. This module proves that compatibility for the trace half of the Hecke operators
at the torsion stages, up to the factor `|U / V|`.
