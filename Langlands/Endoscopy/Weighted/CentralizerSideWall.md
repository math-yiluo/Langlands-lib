# Heights of unipotent points along a wall cocharacter

Module `Langlands.Endoscopy.Weighted.CentralizerSideWall`.

## Setting

Let `F` be a nonarchimedean local field and `G` a connected reductive group over `F`, locally
of finite type. Let `i : A₀ → G` be a split torus with a root realization
`Rr : RootRealization i R`, so that every cocharacter `ν` of `A₀` has a vector `Rr.vector ν` in
the Euclidean space `E`. Let `V : LeviTorus Rr m δ.hom θV` be a Levi torus of the Levi factor
`m : M → G`, with split torus `A`, `f : A → A₀` and `fM : A → M`. Write `𝔞` for its subtorus
space `Rr.subtorusSpace V.f`. Let `D : TwistedHeightData B U M R 𝔞` be height data with
`D.embedM = rationalPoints.map m` and `D.θ = rationalPoints.map δM`, where
`m ≫ δ = δM ≫ m`. Assume that `D` realizes the pairing (`Rr.RealizesPairing V.f V.fM D.pair`)
and the unipotent groups (`Rr.RealizesUnipotent V.f D.N`): at the chamber of a regular
cocharacter `τ` of `A`, `D.N` is the group of rational points of the dynamic unipotent subgroup
`U_G(τ ≫ f ≫ i)`.

## Main statements

`RootRealization.latticePairing_nonneg_of_wall`. Let `S` and `S'` be chambers of the subtorus
space of `f : A → A₀`, adjacent along `v` (`IsAdjacentAlong`). Let `q` be a cocharacter of `A`
with vector `x_q = Rr.vector (q ≫ f)`, such that

- `⟪v, x_q⟫ = 0`;
- `x_q` has the weak signs of `S` on every root `α ∈ R` whose restriction to the subtorus space
  is not a multiple of `v`: `⟪α, x_q⟫ ≥ 0` for `α ∈ S`, and `⟪α, x_q⟫ ≤ 0` for `α ∉ S`.

Let `τ` be a regular cocharacter of `A` whose chamber `posSet R (Rr.vector (τ ≫ f))` is `S` or
`S'`. Then every relative root of `A₀` that is nonnegative on `τ ≫ f` is nonnegative on
`q ≫ f`.

`TwistedHeightData.inner_height_eq_zero_of_wall`. In the setting above, let `S`, `S'`, `v` and
`q` (a cocharacter of the Levi torus) be as in the first statement, with subtorus `f = V.f`.
Let `β` be a character of `G_m`. Let `d ∈ E` compute the character
`∑_{(q ≫ f) ≫ α = β} dim 𝔤_α · α` of `A₀`, that is,
`⟪d, Rr.vector ν⟫ = ⟨∑_{(q ≫ f) ≫ α = β} dim 𝔤_α · α, ν⟩` for every cocharacter `ν` of `A₀`.
Then `⟪d, H_S(n)⟫ = 0` for every point `n` of `D.N S'`, where `H_S(n) = D.height n S`.

This lemma is a step of the positivity argument for the negative Iwasawa heights (Arthur 1976,
Lemma 3.6; Waldspurger 2009, §4.3). There, the character above is the restriction to `A₀` of the determinant of
the centralizer `Z(q)` acting on the `β`-weight space of `q` in the Lie algebra. The theorem
says that the heights of the points of the unipotent group of the adjacent chamber `S'` have
no component along such vectors. The only geometric input is that the dynamic parabolic of the
wall cocharacter contains the unipotent groups of both chambers.

## Proof

### Root signs

Let `χ` be a relative root of `A₀` with `⟨χ, τ ≫ f⟩ ≥ 0`. By
`RootRealization.exists_root_of_mem_relativeRoots`, some root `α ∈ R` satisfies
`⟪α, Rr.vector ν⟫ = ⟨χ, ν⟩` for every cocharacter `ν` of `A₀`. So it suffices to show
`⟪α, x_q⟫ ≥ 0`, knowing `⟪α, x_τ⟫ ≥ 0` for `x_τ = Rr.vector (τ ≫ f)`.

- If `⟪α, x_τ⟫ = 0`, regularity of `x_τ` forces the restriction of `α` to the subtorus space to
  vanish, so `⟪α, x_q⟫ = 0` (`inner_eq_zero_of_restrictedRoot_eq_zero`).
- If `⟪α, x_τ⟫ > 0` and the restriction of `α` is `t • v`, then
  `⟪α, x_q⟫ = t ⟪v, x_q⟫ = 0`, because `x_q` lies in the subtorus space
  (`inner_restrictedRoot_of_mem`).
- Otherwise `α` lies in the chamber of `τ`, so `α ∈ S` directly or `α ∈ S'`. In the second
  case, adjacency gives `α ∈ S`, because `α` is not a multiple of `v`. Then the sign hypothesis
  on `x_q` gives `⟪α, x_q⟫ ≥ 0`.

### Heights

Put `μ = (q ≫ f) ≫ i`, a cocharacter of `G`.

1. **The groups.** `dynamicBaseRepresentability` gives closed subgroups `iP : P → G` and
   `iZ : Z → G` representing the dynamic parabolic `P_G(μ)` and the centralizer `Z_G(μ)`. The
   torus `A₀` centralizes `μ` (`range_le_centralizer_groupHom_comp`), so `i` factors as
   `s ≫ iZ`, and through `Z_G(μ) ≤ P_G(μ)` (`Dynamic.centralizer_le_parabolic`) also as
   `sP ≫ iP`.
2. **The character `ψ`.** The cocharacter `(q ≫ f) ≫ s` of `Z` is central
   (`isCentral_comp_iff_le_dynamicCentralizer`). Let `ψ` be the weight-fibre character
   `weightFibreCharacter iZ ((q ≫ f) ≫ s) isSplitTorus_gm _ β`: the determinant of `Z` acting
   on the `β`-weight space of `(q ≫ f) ≫ s` in `Lie G`. By `weightFibreCharacter_restrict` and
   `s ≫ iZ = i`, its restriction to `A₀` is `∑_{(q ≫ f) ≫ α = β} dim 𝔤_α · α`. So `d` computes
   the restriction of `ψ` to `A₀`.
3. **Invariance.** `δ` fixes `f ≫ i` (`LeviTorus.fixed`), hence fixes `μ`. By
   `Dynamic.weightFibreCharacter_invariant`, `ψ` is fixed by every endomorphism `eZ` of `Z`
   with `eZ ≫ iZ = iZ ≫ δ`.
4. **The fixed character.** `TwistedHeightData.exists_fixedCharacter_pair_eq_inner` gives
   `φ : M → Z` with `φ ≫ iZ = m` and a `D.θ`-fixed character `χ = ψ ∘ φ` of `M` with
   `D.pair χ H = ⟪d, H⟫` for every `H` in `𝔞`. So it remains to show
   `D.pair χ (H_S(n)) = 0`.
5. **The weight on `P`.** `Dynamic.exists_parabolicCharacterWeight`, applied to `ψ` and the
   compact subgroup `U.K`, gives a homomorphism `wt : P(F) → ℝ`. It equals `|ψ(z)|` at the
   image in `P(F)` of a point `z` of `Z(F)`, it equals `1` on the points over `U.K`, and it
   equals `1` on the points over the dynamic unipotent subgroup of any cocharacter of `P`.
6. **The unipotent groups lie in `P`.** Let `T` be `S` or `S'`. By
   `RootRealization.exists_regular_cocharacter`, `T` is the chamber of a regular cocharacter
   `τ` of the Levi torus, so `D.N T` is the group of rational points of `U_G((τ ≫ f) ≫ i)`.
   By the root-sign statement and
   `RelativeRoot.unipotent_le_parabolic_of_nonnegative_rootSupport` (this needs `G` smooth and
   connected), `U_G((τ ≫ f) ≫ i) ≤ P_G(μ)`. So every `u ∈ D.N T` is the image of a point `p` of
   `P(F)` (`SubgroupFunctor.rationalPoints_eq_range`). Moreover `wt p = 1`, because `p` lies
   over the dynamic unipotent subgroup of the cocharacter `(τ ≫ f) ≫ sP` of `P`.
7. **Conclusion.** A point `x` of `M(F)` maps to the point of `P(F)` obtained from `φ(x)`
   through `Dynamic.centralizerToParabolic`. Its image in `G(F)` is `m(x) = D.embedM x`, and
   `wt` takes the value `|ψ(φ(x))| = |χ(x)|` there (`rationalCharacterEval_characterRestrict`).
   With steps 5 and 6, `TwistedHeightData.pair_height_eq_zero_of_hom` gives
   `D.pair χ (H_S(n)) = 0` for `n ∈ D.N S'`, and step 4 turns this into `⟪d, H_S(n)⟫ = 0`.

## References

- J. Arthur, *The characters of discrete series as orbital integrals*, Invent. Math. 32 (1976),
  205–261, Lemma 3.6, p. 221. In its proof, the heights of the points of `N_{P'}` are studied
  through the parabolic subgroup `P* ⊃ P, P'` of the common wall; here that role is played by
  the dynamic parabolic `P_G(μ)` of the wall cocharacter.
- J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009),
  §4.3, pp. 143–144.
