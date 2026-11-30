# The joint convergence domain of the four integrals of the test-vector chain (statement)

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionChainDomain`,
namespace `Langlands.HarishChandraSchwartz.WeakExpansion`.

This module defines a set of unramified parameters (`chainDomain`) and states, as the
proposition `ChainDomainInteriorNonemptyStatement`, that it has nonempty interior. It proves
nothing about it.

## Notation

The setting is that of the module `RationalWeakExpansionCFamily`: `F` is a nonarchimedean local
field, `G` a connected reductive group over `F` (`hG`), `i : T → G` a maximal split torus (`hi`),
`ν` a generic cocharacter (`hν`), `I, I'` sets of simple roots with standard cocharacters `ζ`,
`ζ'` (`hζ`, `hζ'`), and `n` a point of the normalizer of `T` with
`n M_I n⁻¹ ≤ M_{I'}` (`hn`).

- `θ_s` (`θs`) is the cocharacter `conjugatedCocharacter i ζ n` composed with `i`. Its dynamic
  parabolic `P(θ_s)` is `s·P`, and its Levi `Z_G(θ_s)(F)` is `(s·M)(F)`
  (`DynamicOppositeStandardIntertwining.levi θs`).
- `ψ₊` (`ψpos`) and `ψ₋` (`ψneg`) are the auxiliary cocharacters
  `auxiliaryCocharacter i (±ζ') (conjugatedCocharacter i ζ n)` composed with `i`. Their dynamic
  parabolics are `P_s` and `P̃_s` of Waldspurger V.1, and they have the same centralizer as `θ_s`
  (`centralizer_auxiliary`, applied with `outerCentralizer_pos`).
- `K` is a compact open subgroup of `G(F)` (`hK`).
- For cocharacters `ψ, ψ'` with the centralizer of `θ_s` and a smooth representation `A` of
  `Z_G(θ_s)(F)`, `pairFullDomainRegion θs K hK ψ hψ ψ' A` (module `DynamicCommonLeviComposition`)
  is the set of unramified parameters `w` of `Z_G(θ_s)` at which the standard intertwining
  integral from `P(ψ)` to `P(ψ')` on the normalized induction of `A ⊗ w` converges fully, for the
  quotient measure on `(U(ψ) ∩ U(ψ')) \ U(ψ')` normalized at `K`.

## Definition

`chainDomain hG hi hν I I' hζ hζ' n hn K hK A A'`, for smooth representations `A`, `A'` of
`Z_G(θ_s)(F)`, is the set of unramified parameters `w` of `Z_G(θ_s)` such that

1. `w ∈ pairFullDomainRegion θs K hK θs rfl ψ₊ A`: the integral `J_{P_s|s·P}` on `A ⊗ w`
   converges fully;
2. `w⁻¹ ∈ pairFullDomainRegion θs K hK θs rfl ψ₋ A'`: the integral `J_{P̃_s|s·P}` on `A' ⊗ w⁻¹`
   converges fully;
3. `w⁻¹ ∈ pairFullDomainRegion θs K hK ψ₊ _ θs A'`: the integral `J_{s·P|P_s}` on `A' ⊗ w⁻¹`
   converges fully;
4. `w⁻¹ ∈ pairFullDomainRegion θs K hK ψ₊ _ ψ₋ A'`: the integral `J_{P̃_s|P_s}` on `A' ⊗ w⁻¹`
   converges fully.

## Statement

`ChainDomainInteriorNonemptyStatement hG hi hν I I' hζ hζ' n hn K hK`: for all smooth
representations `A`, `A'` of `Z_G(θ_s)(F)` (in one universe) that are admissible and
unitarizable, if `G(F) = (s·P)(F) K` and `G(F) = P_s(F) K`, then the interior of
`chainDomain … K hK A A'` is nonempty.

In the application, `A` and `A'` are the conjugates `ⁿπ` and `ⁿ(π̌)` of a square-integrable
representation `π` of `M_I(F)` and of its smooth dual (`thetaConjugateRep`), and `K` is the
special maximal compact subgroup. The two Iwasawa decompositions are hypotheses of the
statement. The thresholds of the Library (`exists_threshold_mem_pairFullDomainRegion_of_data`,
module `ActualCommonLeviUnitaryThreshold`) need the decomposition `G(F) = P(ψ)(F) K` for the
source cocharacter `ψ` of each integral, which is `θ_s` for the first two integrals and `ψ₊` for
the last two.

## Relation to the source

Source: J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered as
`waldspurger-2003-plancherel`.

- Théorème IV.1.1 (printed p. 278, one-based PDF p. 44): for `π` of finite length there is `R`
  such that `J_{P'|P}(π ⊗ χ)` is given by convergent integrals when `⟨Re χ, α⟩ > R` for all
  `α ∈ Σ(P) ∩ Σ(P̄')`.
- V.1 and the proof of Proposition V.1.1 (printed pp. 288–292, one-based PDF pp. 54–58) use the
  operators `J_{P_s|s·P}`, `J_{P̃_s|s·P}`, `J_{s·P|P_s}` and `J_{P̃_s|P_s}` through their rational
  continuations, and compose them by IV.1 (12) (printed p. 283).

The source does not state that the four integrals converge simultaneously on an open set; this
is a **derived** statement. Here is why it is expected to hold, in the notation of the threshold
regions. Let `θ_T`, `ζ'_T` be lifts of `θ_s`, `ζ'` to a split component of `Z_G(θ_s)`. The
auxiliary cocharacters lift to `N₊ ζ'_T + θ_T` and `−N₋ ζ'_T + θ_T` with `N₊, N₋ ≥ 0`. A
relative root `α` tested by the region of one of the integrals satisfies:

- for `J_{P_s|s·P}`: `⟨α, θ_T⟩ > 0` and `⟨α, N₊ζ'_T + θ_T⟩ < 0`, hence `⟨α, ζ'_T⟩ < 0`;
- for `J_{P̃_s|s·P}`: `⟨α, θ_T⟩ > 0` and `⟨α, −N₋ζ'_T + θ_T⟩ < 0`, hence `⟨α, ζ'_T⟩ > 0`;
- for `J_{s·P|P_s}`: `⟨α, N₊ζ'_T + θ_T⟩ > 0` and `⟨α, θ_T⟩ < 0`, hence `⟨α, ζ'_T⟩ > 0`;
- for `J_{P̃_s|P_s}`: `⟨α, N₊ζ'_T + θ_T⟩ > 0` and `⟨α, −N₋ζ'_T + θ_T⟩ < 0`, hence
  `(N₊ + N₋)⟨α, ζ'_T⟩ > 0`.

So the first integral needs `⟨Re w, α⟩` large on roots with `⟨α, ζ'_T⟩ < 0`, and the other three,
evaluated at `w⁻¹` (real part `−Re w`), need `⟨Re w, α⟩` very negative on roots with
`⟨α, ζ'_T⟩ > 0`. A real part in the direction of `−ζ'_T` far from the origin satisfies all four
conditions, as in `exists_joint_region_point` (module `RationalWeakExpansionJointDomainProof`)
for the first two integrals.

## Imports

`RationalWeakExpansionJointDomainProof`, which provides the notation, `pairFullDomainRegion`
and the instances on the Levi and quotient spaces through its imports.
