# Normalized local intertwining operators of `GL_N(ℝ)` and `GL_N(ℂ)`

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607. `F` carries the Haar measure self-dual for a fixed
  nontrivial character `ψ`, the unnormalized operators `M(σ, π, s)` are taken for this
  measure, and the normalized operators are
  `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s) : I(π, s) → I(σπ, σs)`. Here `r` is the
  Rankin–Selberg factor of §I.1, with the archimedean factors of the Langlands parameters
  (module `Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor`).
  For these archimedean `L`- and `ε`-factors MW refer, in the paragraph following the
  formula for `r`, to Shahidi [Sh3].
- F. Shahidi, *Local coefficients as Artin factors for real groups*, Duke Math. J. 52
  (1985), 973–1007, MW's [Sh3], §3, printed pp. 988–991: the `L`- and `ε`-factors of the
  one- and two-dimensional representations of the Weil group of `ℝ`, extended
  multiplicatively to sums, and their comparison with local coefficients.

## Definitions

`F` is `ℝ` or `ℂ` with its Borel σ-algebra, `S : ParameterSystem F` is its archimedean
Langlands data (`realParameterSystem` or `complexParameterSystem`), and `a ∈ Fˣ` indexes
the additive character `ψ_a` (`realScaledCharacter a` or `complexScaledCharacter a`). Every
nontrivial unitary additive character of `F` is some `ψ_a`.

- `IsNormalizedPresentation S a σ π P` says that the meromorphic family `P` presents
  `N(σ, π, ·)` for `ψ_a`. There are Langlands parameters `ds` of the blocks
  (`IsBlockParameters`) and a presentation `P₀` of `M(σ, π, ·)` for the measure
  `S.selfDualMeasure a` self-dual for `ψ_a` (`IsUnnormalizedPresentation`), such that for
  every `s ∈ ℂ^m`
  `(r_num(s) den₀(s)) • num(s) = (den(s) r_den(s)) • num₀(s)`.
  Here `r = r_num / r_den`, with `r_num = normalizingNumerator S σ ds` and
  `r_den = normalizingDenominator S σ ds a`, and `(den, num)`, `(den₀, num₀)` are the
  denominators and numerators of `P` and `P₀`. Wherever `den(s)`, `den₀(s)` and
  `r_num(s)` do not vanish, this says `den(s)⁻¹ num(s) = r(σ, π, s)⁻¹ den₀(s)⁻¹ num₀(s)`,
  that is, `N = r⁻¹ M`. The relation is an identity of maps of `(𝔤, K)`-modules
  `I(π, s) → I(σπ, σs)` at every `s`, so it involves no division. It determines the
  meromorphic family `N(σ, π, ·)` from `M(σ, π, ·)` and the parameters. The parameters
  are quantified existentially. For irreducible admissible blocks this loses nothing:
  the parameter lists allowed by `IsParameter` are canonical (for `F = ℝ` every induced
  block has positive weight), by the Langlands classification such a list is unique up to
  the order of its blocks, and the Library's pair factors do not depend on that order
  (`realPairLFactor_perm`, `realPairEpsilon_perm`, `complexPairLFactor_perm`,
  `complexPairEpsilon_perm`). The module `NormalizingFactor` explains this; neither module
  proves the uniqueness.
  - The convergence region in the definition of `IsUnnormalizedPresentation` makes the
    agreement of `N(σ, π, s)` with `r(σ, π, s)⁻¹` times the convergent integral a
    consequence of the definitions. This module does not prove that consequence.
- `IsNormalizedHolomorphicAt S a σ π s` says that `N(σ, π, ·)` is holomorphic at `s`:
  some presentation of it has nonvanishing denominator at `s` (`IsHolomorphicAt`).
- `IsNormalizedValue S a σ π s A` says that the map of `(𝔤, K)`-modules
  `A : I(π, s) → I(σπ, σs)` is the value `N(σ, π, s)`: it is `den(s)⁻¹ num(s)` for a
  presentation regular at `s` (`IsValueAt`).

Families of normalized operators along other parameter maps, such as those of MW §I.11,
are formed with `IsRestrictedPresentation` applied to `IsNormalizedPresentation S a σ π`.

The Weyl representatives in the integrals are the Tits lifts `weylRepresentative` of the
module `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`, with the
conventions of the `p`-adic module `Langlands.Representation.NormalizedIntertwining.Basic`.

## Scope

This module contains definitions only. It does not prove that presentations of
`N(σ, π, ·)` exist, nor that values at regular points are independent of the
presentation.
