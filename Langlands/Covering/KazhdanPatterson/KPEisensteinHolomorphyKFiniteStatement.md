# Normalized Eisenstein series on compact-finite sections

`Langlands.KazhdanPatterson.KPEisensteinHolomorphyKFiniteStatement` formulates the last
assertion of Kazhdan and Patterson, *Metaplectic forms*, §II.1, Theorem II.1.3 (pp. 111–113),
for sections finite under the archimedean compact subgroup. This module states the assertion.

## Cover and sections

As in `KPEisensteinHolomorphyStatement`, let `K` be a number field containing a primitive
`n`-th root of unity with `n > 0`. Take the cover of `GL_r(𝔸_K)` by `μ_n(K)` built by
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` with parameter `c`, the given local
Steinberg data, tame lifts and topologies, and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. The statement requires the same centrality,
Hilbert symbol, torus injectivity, openness and local homeomorphism hypotheses as the cited
Library statement. For every injective coefficient character `ε` it asserts
`KPEisensteinHolomorphyKFiniteProperties`. This latter predicate makes sense for general
restricted-product data `D`, coefficients killed by `n`, and rational lift `σ`.

For a quasicharacter `ω` satisfying `IsKPEisensteinCharacter D c σ ε ω` with real exponent
`l` given by `IsKPEisensteinExponent`, let `S` consist of the elements `f` of
`kpEisensteinSections D c σ hOpen hπ hA hσ ω` satisfying
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`.
Thus the right translates by the preimage of the standard archimedean compact subgroup
(orthogonal at real places and unitary at complex places) span a finite-dimensional complex
space. The definitions of this projection and subgroup come from `KPCoverEisensteinInstance`.
The ambient functions remain complex-valued functions on the cover.

## Assertion

For each `i < j`, there exists a Hecke character `χᵢⱼ` satisfying
`IsKPRootPowerHeckeCharacter D c ω i j χᵢⱼ`. This uses the lift-independent expression
`ω(mⁿ [m,m′]^{n(n−1)/2})` explained in `KPEisensteinHolomorphyStatement`. Take any such
characters and any completed L-functions `Λᵢⱼ` satisfying `HeckeCharacter.IsCompletedLFunction`.

Consider any family `Eis` and common set `U ⊆ ℂʳ` with both of the following properties.

* For `IsKPEisensteinDominant (l + Re ν)`, every `f ∈ S` and every flat Borel family `F`
  through `f`, one has `Eis ν f = kpEisensteinSeries D σ (F ν)`.
* For every `f ∈ S` and every `g` in the cover, `ν ↦ Eis ν f g` satisfies `IsMeromorphicOn`
  with domain of holomorphy `U`.

For each `f ∈ S` and `g`, take a point `ν₀` such that `l + Re ν₀` is weakly decreasing and
`χᵢⱼ ‖·‖^{n(ν₀ᵢ − ν₀ⱼ)} ≠ ‖·‖` as idele characters for every `i < j`. Then there exist a
neighbourhood `W` of `ν₀` and a function `h` with `DifferentiableOn ℂ h W` such that

`h(ν) = (∏_{i<j} Λᵢⱼ(1 + n(νᵢ − νⱼ))) Eis ν f g`

at every point of `W ∩ U` where each factor is analytic at its argument. The shift and the
factor `n` express the twist of the root character by the flat parameter, followed by the
idele norm in the normalizing L-function. The completed factors use the same Tate normalization
as in `KPEisensteinHolomorphyStatement`.

The restriction to `S` applies to both hypotheses on `Eis` and to its normalized values.
In particular the formulation requires no continuation data on sections outside `S`.
