# Continued Borel expansion for compact-finite sections

`KPContinuedConstantTermKFiniteStatement` asserts a meromorphic Borel constant term with
holomorphy domain `U` and its expansion as a Weyl sum on `U ∩ DM` for every continuation
on compact-finite sections of the Kazhdan–Patterson cover. It supplies intertwining
coefficients with a single domain `DM` for each such section.

`KPContinuedConstantTermKFiniteProperties` uses the restricted-product cover and rational
lift of `KPContinuedConstantTermProperties`. The statement takes the Hilbert-symbol data
and an injective character `ε` of `μ_n(K)`. For an Eisenstein character `ω` of real exponent
`l`, restrict `kpEisensteinSections D c σ hOpen hπ hA hσ ω` to the set `S` of sections satisfying
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`. Their right
translates under the preimage of the standard archimedean compact subgroup span a
finite-dimensional complex space, as in `KPCoverEisensteinInstance`.

Take any `Eis` and `U` with the following properties for every `f ∈ S`. In the convergence
chamber, `Eis ν f` equals the series of every flat family through `f`. For every `g` its
value is meromorphic in `ν` with holomorphy domain `U`. The map `Eis ν` still has the full
function space as source. Its behavior on sections outside `S` is immaterial.

For each `f ∈ S` there exist a covolume-one additive adelic Haar measure `μ`, coefficients
`Mw w ν` and a domain `DM` such that

* each evaluation `Mw w ν g` is meromorphic with holomorphy domain `DM`, common to all `w, g`,
* in the convergence chamber the integral for `w` using `μ` and any flat family through `f`
  equals `Mw w ν g` times the height character at `wν` of any Iwasawa diagonal of `g`,
* the Borel constant term of `Eis ν f` at every `g` is meromorphic with holomorphy domain `U`,
* on `U ∩ DM` that constant term equals the sum over `w` of the flat twists of `Mw w ν`
  by `wν`, where `(wν)ᵢ = ν(w⁻¹ i)`.

The flat twist is a formula on functions. It requires no assertion that `Mw w ν` is itself
in `S`. This is the continued form of the convergent expansion of Kazhdan and Patterson,
*Metaplectic forms*, Proposition II.1.2 (p. 110), motivated by the meromorphic continuation
in Theorem II.1.3 (p. 111). Meromorphy of the average on the entire supplied domain and
agreement for every such continuation are explicit parts of this formulation. This module
only states the result.
