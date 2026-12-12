# Holomorphy of the normalized Borel constant term for compact-finite sections

`KPNormalizedConstantTermHolomorphyKFiniteStatement` specializes
`KPNormalizedConstantTermHolomorphyKFiniteProperties` to the number field cover of
`GL_r(𝔸_K)` defined by the Kazhdan–Patterson Hilbert symbol, with its rational splitting
and an injective character `ε` of `μ_n(K)`. The general property takes restricted-product
cocycle data `D`, a rational lift `σ` and coefficients killed by `n`.

For an Eisenstein character `ω` of real exponent `l`, let `S` consist of the sections in
`kpEisensteinSections D c σ hOpen hπ hA hσ ω` whose right translates by the full preimage
of `kpArchimedeanCompact K r` under `kpCoverProjection D` span a finite-dimensional complex
space. This is the `IsInfiniteSubgroupFinite` condition used in `KPCoverEisensteinInstance`.
We use `S` in all three section quantifiers of `KPNormalizedConstantTermHolomorphyProperties`.
The map `Eis ν` still acts on the ambient space of complex-valued functions on the cover.
For every `f ∈ S` it agrees in the convergence chamber with the series of every flat family
through `f`, and at every `g` its evaluation is meromorphic in `ν` with holomorphy domain `U`.
No continuation data on the other sections are required.

Write `χᵢⱼ` for the supplied Hecke root characters, `Λᵢⱼ` for their completed L-functions and
`zᵢⱼ(ν) = n(νᵢ − νⱼ)`. Fix `f ∈ S` and a point `ν₀` for which `l + Re ν₀` is weakly decreasing
and `χᵢⱼ ‖·‖^{zᵢⱼ(ν₀)} ≠ ‖·‖` for every `i < j`. There exists a neighbourhood `W` of `ν₀`
such that for every `g` there is a holomorphic function on `W` agreeing with

`(∏_{i<j} Λᵢⱼ(1 + zᵢⱼ(ν))) · borelConstantTerm(Eis ν f)(g)`

on `W ∩ U` wherever each factor is analytic at its indicated argument. The constant term
uses `kpNumberFieldUnipotentLiftFamily`. The neighbourhood is common to all `g`.

This statement isolates the normalized constant-term calculation in Kazhdan and Patterson,
*Metaplectic forms*, §II.1, Theorem II.1.3 and its proof on pp. 111–113. The restriction
allows the continuation hypotheses and the cancellation argument to be formulated on the
same compact-finite domain. This module states the result and leaves its proof separate.
