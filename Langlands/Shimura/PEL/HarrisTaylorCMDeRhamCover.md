# The ball cover of the Harris CM double quotient and its de Rham complex

The module `Langlands.Shimura.PEL.HarrisTaylorCMDeRhamCover` writes the single adelic double
quotient `Sh_U(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / K_f` of a Harris CM level as a quotient of the ball
times the finite adelic points. It specializes the equivariant de Rham complex of the modules
`Langlands.Sheaf.Equivariant.SmoothFormComplex`, `SmoothFormExactness`, `SmoothFormSoftness` and
`SmoothFormCutoffs` to that cover. For a division algebra it proves that this complex computes
the ordinary cohomology of the sheaf of equivariant locally constant functions on `Sh_U(ℂ)`.

In the Library `Sh_U(ℂ)` is `cmHarrisComplexPoints D C U`, with quotient map
`cmHarrisComplexProjection D C U`. Here `X = C.Domain` is the quotient `G(ℝ) / K∞` of the real
Harris group by `harrisKInfinity`. This double quotient is one copy in the uniformization of
Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1,
printed p. 92. There the complex points `X_U(ℂ)` of the PEL moduli scheme are a disjoint union
of `#ker¹(ℚ, G)` copies of this quotient. The Library expresses that indexed uniformization
separately, as `CMHarrisComplexUniformization.homeomorph`. This module works with one copy
`cmHarrisComplexPoints D C U` throughout and does not involve the moduli scheme.

## Archimedean normalization

This part is in the namespace `Langlands.Shimura`, for the real Harris group
`HarrisRealGroup (r + 1) I d` with `I` finite.

- `harrisScalarNormalization r I d : G(ℝ) →* G(ℝ)` is `a ↦ a · s(√|ν(a)|)⁻¹`, where `ν` is the
  multiplier of `harrisArchimedeanInvolution` and `s` is the split central scalar
  `harrisSplitCentralScalar` (`harrisScalarNormalization_apply`). It is a homomorphism because
  the scalars are central.
- The hypothesis `hpos` says that every real multiplier is positive:
  `0 < (ν a : ℝˣ).val` for all `a : HarrisRealGroup (r + 1) I d`.
  `harrisMultiplier_pos_of_rank` derives it from the rank alternative
  `3 ≤ r + 1 ∨ ∃ i, i ≠ d`, by the Library theorem `harrisRealGroup_multiplier_positive`.
- Under `hpos`, `harrisScalarNormalization_mem_ker` shows that the normalization has
  multiplier `1`, and `harrisNormOne hpos : G(ℝ) →* G¹` is the resulting homomorphism to the
  norm-one group `HarrisUnitaryGroup (r + 1) I d`. Its image in `G(ℝ)` is
  `a · s(√ν(a))⁻¹` (`harrisNormOne_inclusion`). It acts on the norm-one domain compatibly
  with the action of `a` on `X` (`harrisUnitaryDomainInclusion_harrisNormOne`), since the
  central scalar lies in `K∞`.
- `harrisUnitaryDomainHomeomorph_smul` and `harrisUnitaryDomainHomeomorph_symm_smul` say that
  the Library homeomorphism `harrisUnitaryDomainHomeomorph` from the norm-one domain to the
  ball `HarrisNegativeBall r` (the open set `harrisNegativeBallSet r` of `z ∈ ℂ^r` with
  `∑ |z_i|² < 1`) is equivariant for the norm-one group. `harrisUnitaryDomainHomeomorph_mk`
  evaluates it on a coset.
- `harrisBallDomainMap I d : HarrisNegativeBall r → X` is the inverse of that homeomorphism
  followed by `harrisUnitaryDomainInclusion`. It is continuous, open and injective
  (`continuous_harrisBallDomainMap`, `isOpenMap_harrisBallDomainMap`,
  `harrisBallDomainMap_injective`). Under `hpos` it is surjective
  (`harrisBallDomainMap_surjective`), because every point of `X` then has positive coset
  equal to that of `1`, so `exists_harrisUnitaryDomain_translate` applies.
- `harrisBallDomainHomeomorph hpos : HarrisNegativeBall r ≃ₜ X` is the resulting homeomorphism
  (`harrisBallDomainHomeomorph_apply`). `harrisBallDomainMap_smul` shows that it carries the
  action of `harrisNormOne hpos a` on the ball to the action of `a` on `X`.

## The ball cover

The rest of the module is in the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`,
for the data `D`, `C`, `U` of `HarrisTaylorCMBettiCohomology`. There `G(ℚ)` is
`D.rationalInvolution.similitudes`, `G(𝔸_f)` is `D.rationalInvolution.FiniteAdelicPoints` and
`K_f` is the subgroup underlying `U`.

- `isOpenMap_cmHarrisComplexProjection`: the quotient map `X × G(𝔸_f) → Sh_U(ℂ)` is open,
  because the saturation of a set is the union of its translates by `G(ℚ) × K_f`.
  `cmHarrisComplexProjection_mul_level` is invariance under right multiplication by `K_f`.
- `CMHarrisCoverGroup D U` is the group `G(ℚ) × K_f`. It acts on `G(𝔸_f)` by
  `(γ, k) • g = γ g k⁻¹` (`cmHarrisCoverGroupMulAction`, `cmHarrisCoverGroup_smul_def`), by
  continuous translations.
- `cmHarrisCoverAction D C U hpos (γ, k)` is the ball map `harrisBallMap` of
  `harrisNormOne hpos (C.rationalMap γ)` on `ℂ^r`. On the ball it is the action of that
  norm-one element (`cmHarrisCoverAction_val`). `isSmoothAction_cmHarrisCoverAction` shows
  that it is a smooth action on the ball in the sense of
  `SmoothFormExactness.IsSmoothAction`; smoothness is `contDiffOn_harrisBallMap`.
  `cmHarrisCoverAction_eq_self` says that elements with trivial rational component act
  trivially on the ball. `cmHarrisCover_actRel_iff` unfolds the labelled pairs
  `SmoothFormExactness.actRel`: `(γ, k)` relates `(z, g)` to `(z', g')` exactly when
  `z' = harrisNormOne hpos (C.rationalMap γ) • z` and `g' = γ g k⁻¹`.
- `cmHarrisBallProjection D C U : Ball × G(𝔸_f) ⟶ Sh_U(ℂ)` is
  `(z, g) ↦ [harrisBallDomainMap z, g]` (`cmHarrisBallProjection_apply`). It is constant on
  labelled pairs (`cmHarrisBallProjection_rel`), its fibres are orbits
  (`cmHarrisBallProjection_orbit`), it is open (`isOpenMap_cmHarrisBallProjection`), and under
  `hpos` it is surjective (`cmHarrisBallProjection_surjective`).
  `cmHarrisBallProjection_mul_level` is invariance under right multiplication by `K_f`.

So under `hpos` the level `Sh_U(ℂ)` is the quotient of `Ball × G(𝔸_f)` by `G(ℚ) × K_f`.

## Free slices

The section `Slices` assumes `S : CMHarrisCompactComponents D C U`, a finite family of
compact component charts of `Sh_U(ℂ)` with their lattice coverings. For a division algebra
`cmHarrisCompactComponents D C U hdiv` provides one.

- `t2Space_cmHarrisComplexPoints D C U S`: `Sh_U(ℂ)` is Hausdorff, since the chart
  `S.chart` identifies it with a finite disjoint union of Hausdorff component quotients.
- The coefficients are a complex normed space `Vc` (`NormedAddCommGroup Vc`,
  `NormedSpace ℂ Vc`) with a homomorphism `ρF : G(ℚ) →* (Vc →L[ℂ] Vc)`.
  `cmHarrisCoverCoefficient D U ρF` is the action of `G(ℚ) × K_f` through the first factor.
- `hasFreeSlices_cmHarrisBallProjection D C U hpos S ρF` is the condition
  `SmoothFormExactness.HasFreeSlices` for the cover action, the coefficients and
  `cmHarrisBallProjection`. Every point of `Sh_U(ℂ)` has arbitrarily small open
  neighbourhoods `W` with a small open ball `B` for the sup norm on `Fin r → ℂ` and a coset
  `S_g = g K_f` such that: the translates of `B × S_g` lie in the preimage of `W` and cover it;
  an element relating two points of `B × S_g` has trivial rational component, so it acts
  trivially on `B` and on `Vc`; and two points of `B × S_g` with the same ball coordinate are
  related by an element `(1, k)`.

The proof starts from a component chart `a` and a point `y'` of the norm-one domain over the
given point. The quotient covering `isQuotientCoveringMap_cmHarrisComponent` gives a
neighbourhood `N'` of `y'` whose translates by nontrivial elements of the component lattice
are disjoint from it. A small open ball `B` for the sup norm on `Fin r → ℂ`, around the
corresponding ball point, is chosen inside the preimage of `N'` and of the given open set, and
`g` is the finite adelic part of the chart. If `(γ, k)` relates two points of `B × g K_f`, then `g⁻¹ γ g` lies in `K_f`, and
`cmHarrisComponentSlice_relation` turns the relation into one in the component lattice
between two points of `N'`. Disjointness forces that lattice element to be `1`, hence `γ = 1`.

## The de Rham complex and its cohomology

The rest of the section also assumes `hdiv : ∀ a : A, a ≠ 0 → IsUnit a` (the algebra is a
division algebra) where a statement says so. All sheaves are sheaves of complex vector spaces
on `Sh_U(ℂ)`.

- `cmHarrisFormSheaf D C U hpos ρF q` is `SmoothFormComplex.formSheaf` for this cover. Its
  sections over an open `V` are the `Vc`-valued `q`-forms on the preimage of `V` in
  `Ball × G(𝔸_f)`, smooth in the ball variable and locally constant in `G(𝔸_f)`, satisfying
  the transformation law of `SmoothFormDescent` for the labelled pairs of the action, with
  coefficient `ρF γ` for `(γ, k)`.
- `cmHarrisLocallyConstantSheaf D C U hpos ρF` is `SmoothFormComplex.locallyConstantSheaf`:
  its sections over `V` are the locally constant `Vc`-valued functions `f` on the preimage of
  `V` with `f ((γ, k) • x) = ρF γ (f x)`.
- `cmHarrisFormComplex D C U hpos ρF` is the complex of these form sheaves with the exterior
  derivative, and `cmHarrisFormResolution D C U hpos ρF` is its augmentation from
  `cmHarrisLocallyConstantSheaf` placed in degree zero.
- `quasiIso_cmHarrisFormResolution D C U hpos ρF hdiv`: for a division algebra and a complete
  `Vc` (`CompleteSpace Vc`), the augmentation is a quasi-isomorphism. This is
  `SmoothFormExactness.quasiIso_resolution` with the free slices above.
- `isCSoft_cmHarrisFormSheaf D C U hpos ρF hdiv q`: for a division algebra each form sheaf is
  `c`-soft. This is `SmoothFormCutoffs.isCSoft_formSheaf_of_hasFreeSlices`. Its further
  inputs are the openness and surjectivity of `cmHarrisBallProjection`, the orbit property of
  its fibres, the Hausdorff property of `Sh_U(ℂ)` and the finite dimension of `ℂ^r`.
- `isZero_ordinaryCohomology_cmHarrisFormSheaf D C U hpos ρF hdiv q n`: for a division
  algebra each form sheaf has zero ordinary cohomology in degree `n + 1`. The space
  `Sh_U(ℂ)` is compact by `compactSpace_cmHarrisComplexPoints` and Hausdorff, so
  `isZero_ordinaryCohomology_of_isCSoft` applies.
- `isIso_resolutionComparison_cmHarrisFormResolution D C U hpos ρF hdiv n`: for a division
  algebra and a complete `Vc`, the comparison map `AcyclicResolution.resolutionComparison` of
  the augmentation, for the global sections functor, is an isomorphism in every degree `n`.
  This is `ExactBaseChange.isIso_resolutionComparison_of_acyclic` with the two previous
  results. The statement supplies the quasi-isomorphism instance that `resolutionComparison`
  needs from `quasiIso_cmHarrisFormResolution`.
- `cmHarrisDeRhamIso D C U hpos ρF hdiv n`: for a division algebra and a complete `Vc`, the
  isomorphism from the degree-`n` cohomology of the complex of global sections of
  `cmHarrisFormComplex` to `ordinaryCohomology (cmHarrisComplexPoints D C U) ℂ n` of
  `cmHarrisLocallyConstantSheaf`. It is that comparison map.

## Scope

The theorems about the cover and the de Rham complex assume `hpos`; under the rank
alternative it holds by `harrisMultiplier_pos_of_rank`. The cohomological statements also
assume that `A` is a division algebra. The module does not identify
`cmHarrisLocallyConstantSheaf` with the local system `cmHarrisLocalSystem` of a
representation, and it does not identify the global sections of `cmHarrisFormComplex` with
relative Lie algebra cochains.

The file raises `synthInstance.maxHeartbeats` to `400000`, because synthesizing the action of
the norm-one group on the ball is slow with these imports. It also sets `quotPrecheck false`
for its local notations.
