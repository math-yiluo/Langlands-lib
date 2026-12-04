# Normalized local intertwining operators of `GL_N`

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, printed p. 607. `F` carries the Haar measure self-dual for a fixed
nontrivial character `ψ`, the unnormalized operators `M(σ, π, s)` are taken for this
measure, and the normalized operators are
`N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s) : I(π, s) → I(σπ, σs)`, with `r` the
Rankin–Selberg factor of §I.1 (module
`Langlands.Representation.NormalizedIntertwining.NormalizingFactor`).

## Definitions

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks `π` are smooth representations
in the universe `max uF uV`, as the Library's Rankin–Selberg factors require.

- `IsSelfDualUnnormalizedPresentation F ψ ν σ π P` is `IsUnnormalizedPresentation` for
  the measure of `ν` on the Borel sets of `F`: `P` presents `M(σ, π, ·)` with the
  intertwining integrals for the self-dual measure.
- `IsNormalizedPresentation F ψ ν σ π P` says that the rational family `P` presents
  `N(σ, π, ·)`. There are pair factors `L`, `e` of the pairs `π_i × π̃_j`,
  `(i, j) ∈ inv(σ)` (`IsInversionPairFactors`), and a presentation `P₀` of
  `M(σ, π, ·)` for the self-dual measure, such that for every `s ∈ ℂ^m`
  `(r_num(s) den₀(χ_s)) • num(s) = (den(χ_s) r_den(s)) • num₀(s)`.
  Here `r = r_num / r_den` with `r_num = normalizingNumerator` and
  `r_den = normalizingDenominator`, and `(den, num)`, `(den₀, num₀)` are the
  denominators and numerators of `P` and `P₀`, with `χ_s` the parameter character of `s`
  (`RationalFamily.denAt`). Wherever `den(χ_s)`, `den₀(χ_s)` and `r_num(s)` do not
  vanish, this says `den(χ_s)⁻¹ num(s) = r(σ, π, s)⁻¹ den₀(χ_s)⁻¹ num₀(s)`, that is,
  `N = r⁻¹ M`. The relation is an identity of actual intertwining maps
  `I(π, s) → I(σπ, σs)` at every `s`, so it involves no division and determines the
  meromorphic family `N(σ, π, ·)` from `M(σ, π, ·)`. The pair factors are determined by
  the blocks, so quantifying over them existentially loses nothing.
  - The convergence region in the definition of `IsUnnormalizedPresentation` makes the
    agreement of `N(σ, π, s)` with `r(σ, π, s)⁻¹` times the convergent integral a
    consequence of the definitions. This module does not prove that consequence.
  - When `ψ` is fixed, the existence of the self-dual measure is part of the data `ν`.
- `IsNormalizedHolomorphicAt F ψ ν σ π s` says that `N(σ, π, ·)` is holomorphic at `s`:
  some presentation of it has nonvanishing denominator at `s` (`IsHolomorphicAt`).
- `IsNormalizedValue F ψ ν σ π s A` says that the intertwining map
  `A : I(π, s) → I(σπ, σs)` is the value `N(σ, π, s)`: it is
  `den(χ_s)⁻¹ num(s)` for a presentation regular at `s` (`IsValueAt`).

Families of normalized operators along other parameter maps, such as those of MW §I.11,
are formed with `IsRestrictedPresentation` applied to `IsNormalizedPresentation F ψ ν σ π`.

The Weyl representatives in the integrals are the Tits lifts of `weylRepresentative`.
The Basic module's Markdown explains why: with them, the inverse case `σ' = σ⁻¹` of MW's
§I.1 (1) is compatible with the normalization by the JPSS factors for the fixed `ψ`.

## Scope

This module contains definitions only. It does not prove that presentations of
`N(σ, π, ·)` exist, nor that values at regular points are independent of the
presentation.
