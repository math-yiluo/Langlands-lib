# Vanishing of the Bruhat orbit terms of a cuspidal pairing on a cover

Module `Langlands.Covering.GenuineCuspidalOrbitVanishing`, namespace
`Langlands.Covering.GenuineAutomorphic`.

On a central cover of `GL_r(𝔸_K)`, the pairing of a Borel Eisenstein series with a
pseudo-Eisenstein series along `P`, once unfolded and reindexed along the rational Bruhat
decomposition and its minimal representatives (Mœglin–Waldspurger II.1.7, printed p. 92, (1)–(2)),
is a finite sum of orbit integrals `∫ Φ(σ(w) g) χ(g)` over a fundamental domain of the lifted
stabilizer `σ(P(K) ∩ w⁻¹ B(K) w)`. This module proves that each such orbit integral vanishes when
the average of `χ` along one lifted block radical vanishes.

The step that makes the orbit integral factor through a block-radical average of `χ` is an
integration over the fibres of the group `V` of unitriangular matrices with entries only at the
"cut pattern" positions `(i, j)`, `i < a ≤ j`, `w i < w j` (see below): `Φ(σ(w) ·)` is invariant
under the lift of `V`, and the average of `χ` over `V(K) \ V(𝔸_K)` is its average along the lifted
`(a, b)` radical, since the remaining entries of that radical lie in the unipotent radical of `P`.
The proof sketch in the Markdown of
`Langlands.Covering.KazhdanPatterson.KPEisensteinJetCuspidalComponentReduction` averages instead
over the larger group `N_{B_M} ⋉ (N_P ∩ w⁻¹ B w)` and then reduces to the constant term along `B`;
the cut pattern group reaches the block-radical average directly.

## Setting

- `K` a number field, `E` a group with a homomorphism `p : E →* GL_r(𝔸_K)` and a lift
  `s = σ : GL_r(K) →* E` of the rational points, and `U : UnipotentLiftFamily p s`: continuous
  lifts `U.lift h` of the block radicals `X ↦ blockUnipotent h X` (`h : a + b = r`), agreeing with
  `σ` on rational matrices. The average results (section `InnerAverage`) assume a topology on
  `E` with continuous multiplication and `𝔸_K / K` compact. For the main theorem, `E` is a
  topological group with the Borel σ-algebra and measurable multiplication (`MeasurableMul₂ E`),
  `𝔸_K / K` is compact, the kernel of `p` is central and killed by `n > 0` (`hcent`, `hpow`), and
  `μ` is a left-invariant s-finite measure on `E`.
- `l : upperUnipotent r 𝔸_K →* E` a continuous lift through `p` of the adelic upper unitriangular
  group, agreeing with `σ` on rational points (`hlrat`) and with `U.lift h` on every block radical
  (`hblock`); `μA` a Haar measure on `𝔸_K` with covolume one (`IsCovolumeOneAdeleHaar`).
- `P : BlockShape r`, `w` a permutation increasing on the blocks of `P` (`IsBlockIncreasing P w`).

## Definitions

- `blockUpper h C`: the block unipotent matrix `blockUnipotent h C` as an element of the upper
  unitriangular group.
- `IsCutBlockEntry h w (i, j)`: the entry `(i, j)` of the `(a, b)` block sits at a position
  `(i, a + j)` of the cut pattern `cutPattern a w` (that is, `w i < w (a + j)`).
- `cutEntryBlock h w`: the position in the `(a, b)` block of a cut-pattern position, injective by
  `cutEntryBlock_injective`.
- `cutBlockPart h w M`, `restBlockPart h w M`: the entries of `M` at, respectively away from, the
  cut positions; `restBlockPart_add_cutBlockPart`: they add up to `M`.
- `liftedStabilizer s P w`: the subgroup `σ(P(K) ∩ w⁻¹ B(K) w)` of `E`, the lift of the stabilizer
  in `P(K)` of the Borel coset of the permutation matrix of `w`.

## Results

- `blockUpper_entry`, `upperUnipotent_le_borel`: the strictly upper entries of `blockUpper h C`;
  the upper unitriangular group lies in the upper triangular group.
- `blockUpper_cutBlockPart`: `blockUpper h (cutBlockPart h w M)` is the element of the cut pattern
  group `CutPattern R a w` with the entries of `M` at the cut positions.
- `blockUnipotent_restBlockPart_mem`: for `w` increasing on the blocks of `P`,
  `blockUnipotent h (restBlockPart h w M)` lies in the unipotent radical of `P`. An entry of the
  `(a, b)` block outside the cut pattern has `w i > w j`, so `i` and `j` lie in different blocks
  of `P`.
- `measurePreserving_comp_of_injective`: for a probability measure `η` and an injection
  `ι : J → I` of finite types, `Y ↦ Y ∘ ι` carries `η^I` to `η^J`.
- `blockUnipotentAverage_eq_integral`: for continuous `ψ` left invariant under the lifted rational
  `(a, b)` radical, `blockUnipotentAverage (U.lift h) ψ g` is the integral of
  `X ↦ ψ (U.lift h X · g)` over the adelic `a × b` matrices with the product of `μA` restricted to
  the covolume-one domain `adeleCovolumeDomain K` in every entry.
- `setIntegral_cutPattern_eq_blockUnipotentAverage`: if `χ` is continuous, left invariant under the
  lifted rational `(a, b)` radical and under every `U.lift h X` whose image `blockUnipotent h X`
  lies in the unipotent radical of `P`, then the integral of `v ↦ χ (l v · g)` over the product
  domain `patternAdeleDomain` of the cut pattern group, for `patternAdeleMeasure μA`, is
  `blockUnipotentAverage (U.lift h) χ g`.
- `orbitTerm_liftedStabilizer_mul`: if `Φ` is left invariant under `σ(B(K))` and `χ` under
  `σ(P(K))`, the function `g ↦ Φ (σ(w) g) χ(g)` is left invariant under `liftedStabilizer s P w`.
- `setIntegral_orbitTerm_eq_zero` (**vanishing of a Bruhat orbit term**): in the setting above, let
  `D` be a measurable strict fundamental domain of `liftedStabilizer s P w`, `Φ` continuous and
  left invariant under `σ(B(K))` and under the image of `l`, and `χ` continuous, left invariant
  under `σ(P(K))` and under the `U.lift h X` lying over the unipotent radical of `P`, with
  `blockUnipotentAverage (U.lift h) χ = 0`. If `g ↦ Φ (σ(w) g) χ(g)` is integrable on `D`, then
  `∫_D Φ (σ(w) g) χ(g) dμ = 0`.

## Proofs

`setIntegral_cutPattern_eq_blockUnipotentAverage`. By `blockUnipotentAverage_eq_integral` the
right side is an integral over `(Fin a × Fin b → 𝔸_K)` for the product probability measure `η^{a×b}`
(`η` the restriction of `μA` to the covolume-one domain). The coordinates of the cut pattern group
carry the restriction of `patternAdeleMeasure μA` to `patternAdeleDomain` to the product measure
`η` over the cut positions (`map_patternAdeleDomain`), so the left side is the integral of
`F (Y) = χ (l(v_Y) g)` over these coordinates. For a block matrix `M`, `U.lift h M` is the product
of `U.lift h (restBlockPart M)`, which lies over the unipotent radical of `P`
(`blockUnipotent_restBlockPart_mem`) and is absorbed by `χ`, and of
`U.lift h (cutBlockPart M) = l (blockUpper h (cutBlockPart M))` (`hblock`), whose cut pattern
coordinates are the entries of `M` at the cut positions (`blockUpper_cutBlockPart`). So
`χ (U.lift h M · g) = F (M ∘ cutEntryBlock)`, and `measurePreserving_comp_of_injective` turns the
integral over all entries into the integral over the cut positions.

`setIntegral_orbitTerm_eq_zero`. Put `V = CutPattern 𝔸_K a w` with the rational subgroup
`Γ = rationalPatternSubgroup`, the product domain `C = patternAdeleDomain` and the measure
`ν = patternAdeleMeasure μA`, which is a left and right invariant Haar measure with `ν C = 1`, and
`C` is a fundamental domain of `Γ` (`isFundamentalDomain_patternAdeleDomain`,
`patternAdeleMeasure_domain`). The homomorphism `j = l|_V : V →* E` is continuous and injective
and maps `Γ` into `Λ = liftedStabilizer s P w`: by `hlrat`, `j v = σ(v)` for rational `v`, and
such `v` lies in `B ≤ P`, while `w v w⁻¹` is upper unitriangular because `V ≤ WeylPlus w`.
For `q ∈ Λ`, the matrix `p q` and its inverse have nonzero entries only at positions
`(i, k)` with `i ≤ k` and `w i ≤ w k` (`entry_ne_zero_of_mem_cosetStabilizer`), so conjugation by
`p q` preserves `V` and its rational subgroup (`cutPatternConj`); the uniqueness of lifts of
unipotent groups through `p` (`hom_eq_of_pow_surjective`, using `hcent`, `hpow` and `n` invertible
in `𝔸_K`) gives `j (cj q v) = q · j v · q⁻¹`, and `cj q` is a measure-preserving
automorphism of `(V, ν)` (`measurePreserving_of_preserves_fundamentalDomain`). The integrand
`ψ(g) = Φ (σ(w) g) χ(g)` is left `Λ`-invariant (`orbitTerm_liftedStabilizer_mul`). Its fibre
averages vanish: since `V ≤ WeylPlus w`, `borelLift_weylPlus_conjugate` gives
`σ(w) l(v) = l(w v w⁻¹) σ(w)`, and `Φ` is invariant under the image of `l`, so
`ψ (j v · g) = Φ (σ(w) g) · χ (l v · g)`; integrating over `C` gives
`Φ (σ(w) g) · blockUnipotentAverage (U.lift h) χ g = 0` by
`setIntegral_cutPattern_eq_blockUnipotentAverage` and `hcusp`. The rational invariance of `χ`
needed there comes from `U.lift_rational` and `σ(P(K))`-invariance, as the block radical lies in
`B ≤ P`. Then `setIntegral_eq_zero_of_fibreAverage_eq_zero`
(`Langlands.Analysis.FundamentalDomainUnfolding`) gives `∫_D ψ dμ = 0`.
