# Normalized intertwining and divisor pairing for compact-finite sections

`KPNormalizedIntertwiningHolomorphyKFiniteStatement` asserts a cross-multiplied normalization
formula for each continued intertwining coefficient on a compact-finite section.
`KPIntertwiningDivisorPairingKFiniteStatement` asserts cancellation of two height-weighted
analytic germs on each positive-root divisor. Both specialize the corresponding `KFiniteProperties`
to the Kazhdan–Patterson Hilbert-symbol cover with its rational splitting and an injective
character of `μ_n(K)`.

## Common hypotheses

These are the two properties of `KPNormalizedIntertwiningStatement` with the section
quantifier restricted as in `KPCoverEisensteinInstance`. For each Eisenstein character `ω`
with real exponent `l`, take `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` satisfying
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`. Thus right
translates under the full preimage of the standard archimedean compact subgroup span a
finite-dimensional complex space.

Fix any covolume-one additive adelic Haar measure. For each permutation `w`, a continuation
`M` has meromorphic evaluations with a common holomorphy domain `DM`. In the convergence
chamber, for every flat family through `f` and Iwasawa diagonal `t` of the projection of `g`,
the intertwining integral at `g` equals `‖t‖^{wν} M ν g`, where `(wν)ᵢ = ν(w⁻¹ i)`.

## Normalization

Take Hecke root characters `χᵢⱼ` and their completed L-functions `Λᵢⱼ` for `i < j`.
Put `zᵢⱼ = n(νᵢ − νⱼ)` and `N(w) = {(i,j) | i < j, w j < w i}`. Every `ν₀` with
`l + Re ν₀` weakly decreasing has a neighbourhood `W` such that for every `g` there is a
holomorphic `h` on `W` satisfying

`(∏_{N(w)} Λᵢⱼ(1 + zᵢⱼ)) M ν g = (∏_{N(w)} Λᵢⱼ(zᵢⱼ)) h ν`

on `W ∩ DM` where all displayed L-values have analytic germs. This formulation retains
zeros of the factors without dividing by them.

## Pairing

For `i < j`, put `s = (i j)` and take continuations for `w` and `w s` with possibly
different domains. At `ν₁` suppose `χᵢⱼ ‖·‖^{zᵢⱼ(ν₁)} = 1` for the supplied Hecke root
character and `n((lₘ + Re ν₁ₘ) − (lₖ + Re ν₁ₖ)) < 1` for every `k < m`. Fix `g` with
diagonal `t`. If `c₁, c₂` are analytic at `ν₁` and agree locally with the respective
coefficients at `g` on their domains, then

`‖t‖^{wν₁} c₁(ν₁) + ‖t‖^{(w s)ν₁} c₂(ν₁) = 0`.

The normalization and the pairing isolate steps in the argument of Kazhdan and Patterson,
*Metaplectic forms*, §II.1, pp. 110–113. The formulation asks directly for the scalar
pairing for every positive root, including nonsimple roots, to permit cancellation in a
Weyl sum. Both continuations use the original `f`. No output is assumed to belong to the
section space. This module states both inputs without proving them.
