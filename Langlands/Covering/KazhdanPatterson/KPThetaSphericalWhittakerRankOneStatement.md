# Rank one of the Whittaker coefficient of `V_θ` on vectors spherical away from `S`

`KPThetaSphericalWhittakerRankOneStatement` is the case of
`KPThetaSemilocalWhittakerRankOneStatement` (module
`Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneStatement`) in which the
vectors involved are spherical at the finite places outside `S`. It comes from the proof of
Theorem II.2.5 (b) of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984,
§II.2, p. 126), restricted to the part of `V_θ` fixed by the integral levels away from `S`. The
module states the result and does not prove it.

## Setting

The data and hypotheses are those of `KPThetaSemilocalWhittakerRankOneProperties`, copied
verbatim:

- `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, the adelic cocycle
  data of the number field cover of `GL_{r+1}(𝔸_K)`, the rational lift `σ`, an injective
  `ε : μ_n(K) →* ℂˣ`;
- `ω`, `l`, `χ`, `Λ`, `Eis`, `U` and the residue `θ`, with `V_θ` the span of `θ '' 𝓕₀(ω)`;
- hypothesis (b) of Theorem II.2.5: `KPFinitePlaceWhittakerRankSatisfies … ω v (· = 1)` at every
  finite place `v` with `|n|_v = 1`;
- a finite set `S` of finite places containing every finite place `v` with `|n|_v ≠ 1`,
  realizations `R v` of `V₀(ω_v)` for `v ∈ S` and the tensor product
  `KPRealizationTensorSpace R = ⊗_{v ∈ S} V(R v)`;
- a continuous nontrivial character `ψ : AddChar (Adeles K) Circle` trivial on `K`.

## The statement

`KPThetaSphericalWhittakerRankOneProperties` asserts that there is a linear form `L` on
`⊗_{v ∈ S} V(R v)` with the following property. Let
`T : ⊗_{v ∈ S} V(R v) →ₗ[ℂ] (D.cocycle.Extension → ℂ)` take values in `V_θ` and intertwine the
action of the local cover at each `v ∈ S` on the factor at `v` with right translation by
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`, as in
`KPThetaSemilocalWhittakerRankOneProperties`. Assume in addition:

1. every `T y` is right invariant under `D.liftedLevelAway (Sum.inl '' S)`, the image in the
   adelic cover (`AdelicLevelNeighborhoods`) of the families lying in the lifted levels
   `D.liftedLevel v` at every place and trivial at the places of `S`;
2. `e` is an element of the adelic cover with `D.placeCoordinate (.inl v) e = 1` for `v ∈ S`
   and `D.placeCoordinate (.inl v) e ∈ adelicTameLinearLevel kpNumberFieldIntegralRings
   (kpNumberFieldTamePlaces n) (r + 1) (.inl v)` for every finite place `v ∉ S`.

Then there is `c' : ℂ` with

`borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily …) ψ (T y) e = c' * L y`

for every `y`. The scalar `c'` depends on `T` and `e`; the form `L` does not.

`KPThetaSphericalWhittakerRankOneStatement` asserts these properties for every number field `K`
with `CompactSpace (AdeleQuotient K)` and every choice of the cover data, with the same
quantifiers as `KPThetaSemilocalWhittakerRankOneStatement`.

The level `adelicTameLinearLevel … (r + 1) i` (module `AdelicTameLevels`) is the integral group
`GL_{r+1}(𝒪_v)` at a tame place `i = .inl v` and trivial at the other places. Since `S` contains
the finite places dividing `n`, the group in (1) is the lift of `∏_{v ∉ S finite} GL_{r+1}(𝒪_v)`,
the levels at the archimedean places being trivial, and (2) asks that `e` have integral
coordinates at the finite places outside `S`.

## Relation to the source

In the decomposition `V_θ = V_{θ,S} ⊗ V^S` of Kazhdan and Patterson, `V^S` is the restricted
tensor product of the components `V₀(ω_v)` at the finite places `v ∉ S` and the archimedean
component `V_∞`. A map `T` as above is `y ↦ y ⊗ m` for one `m ∈ V^S`, and condition (1) says that
`m` is fixed by `∏_{v ∉ S finite} K_v`, so `m` is the tensor product of the spherical vectors at
the finite places outside `S` with a vector of `V_∞`. Condition (2) makes right translation by `e`
preserve this subspace. The Whittaker functionals on it are therefore the Whittaker functionals
on `V_∞`, which form a line by the uniqueness recalled on p. 123 (from Theorems I.3.5 and I.6.5),
and the argument of p. 126 gives `W(T y)(e) = ⟨λ_S, y⟩ · ⟨λ_∞, e · m⟩`. The statement is the
assertion with `L = λ_S`; its content beyond the formal manipulations is that archimedean
uniqueness.

## Relation to `KPThetaSemilocalWhittakerRankOneStatement`

The statement is a special case of `KPThetaSemilocalWhittakerRankOneStatement`: it has the same
conclusion under the two additional hypotheses (1) and (2). In the source, the finite places
outside `S` contribute through hypothesis (b) of Theorem II.2.5, the one-dimensionality of the
Whittaker functionals on `V₀(ω_v)`: since every vector of `V_θ` is fixed by the integral levels
outside some finite set of places, the general case is the spherical case for `S ∪ A` with `A`
finite, combined with hypothesis (b) at the places of `A`. This module does not carry out that
reduction; the module `Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneReduction`
does (`kpThetaSemilocalWhittakerRankOne_of_inputs`).
