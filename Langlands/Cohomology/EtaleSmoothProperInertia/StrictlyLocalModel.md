# Automorphisms of a geometric fibre that extend over a strictly henselian base

The module `Langlands.Cohomology.EtaleSmoothProperInertia.StrictlyLocalModel`
proves that an automorphism of a geometric fibre of a smooth proper scheme acts
trivially on étale cohomology when it lies over a field automorphism fixing a
strictly henselian ring over which the fibre is defined. This is the
geometric core of the proof of `SmoothProperModelInertiaStatement`, and a form
of the specialization argument behind Milne, *Étale cohomology* (1980), VI,
Corollary 4.2 (printed p. 230).

## Statement

`cohomologyPullbackWithCoefficients_eq_id_of_strictlyHenselian`. The data are:

- rings `O`, `A`, `Ω` in `Type u`, with `A` strictly henselian local and `Ω` a
  separably closed field, and ring maps `φ : O ⟶ A`, `ι : A ⟶ Ω`;
- `f : 𝒳 ⟶ Spec O` smooth and proper, and `π : X̄ ⟶ 𝒳`, `s̄ : X̄ ⟶ Spec Ω`
  forming a pullback square over `Spec (ι ∘ φ) : Spec Ω ⟶ Spec O`, so
  `X̄ = 𝒳 ×_O Ω`;
- an endomorphism `g` of `X̄` with `g ≫ π = π` and `g ≫ s̄ = s̄ ≫ Spec σ` for a
  ring endomorphism `σ` of `Ω` with `σ ∘ ι = ι`;
- an étale sheaf `𝓜` of `R`-modules on `𝒳` with
  `IsFiniteLocallyConstantEtaleSheaf 𝓜` and `N • 𝟙 𝓜 = 0`, for an integer `N ≠ 0`
  that is a unit in `O`.

Then for every `q` the operator
`cohomologyPullbackWithCoefficients g R q` of the canonical coefficient map
`projectionInverseImageIso R π π g` (`g⁻¹ π⁻¹ 𝓜 ≅ (g ≫ π)⁻¹ 𝓜 = π⁻¹ 𝓜`) is the
identity of `H^q(X̄, π⁻¹ 𝓜)`.

## Proof

Put `𝒳_A = 𝒳 ×_O Spec A`, with projections `pr : 𝒳_A ⟶ 𝒳` and
`π_A : 𝒳_A ⟶ Spec A`; `π_A` is smooth and proper by base change. Let
`t = Spec ι` and `p = (π, s̄ ≫ t) : X̄ ⟶ 𝒳_A`.

1. The square `s̄, p, t, π_A` is a pullback. It is the left half of the given
   pullback square `X̄ = 𝒳 ×_O Ω`, whose right half is the pullback square of
   `𝒳_A` (`IsPullback.of_right`).
2. `g ≫ p = p`. After `pr` both sides are `π`, since `g ≫ π = π`. After `π_A`,
   `g ≫ s̄ ≫ t = s̄ ≫ Spec σ ≫ Spec ι = s̄ ≫ Spec (σ ∘ ι) = s̄ ≫ t`.
3. Coefficients on `𝒳_A`: `pr⁻¹ 𝓜` is finite locally constant
   (`IsFiniteLocallyConstantEtaleSheaf.inverseImage`), so its lift is set-finite
   locally constant (`isSetFLC_sheafLift` of
   [LiftLocallyConstant](LiftLocallyConstant.md)). It is killed by `N`, as
   inverse image is additive, and `N` is a unit in `A` and in `Γ(Spec A, ⊤)`.
4. By `bijective_cohomologyPullback_app_of_smooth_of_isProper` of
   [StrictlyLocalPullback](StrictlyLocalPullback.md), pullback along `p` is
   bijective `H^q(𝒳_A, pr⁻¹ 𝓜) ⟶ H^q(X̄, p⁻¹ pr⁻¹ 𝓜)`. The derived category
   instance on `𝒳_A` is Mathlib's `HasDerivedCategory.standard`; the conclusion
   does not mention it.
5. `cohomologyPullbackWithCoefficients_eq_id_of_surjective` of
   [FixedEndomorphism](FixedEndomorphism.md), with `u = pr` and `p ≫ pr = π`,
   concludes.
