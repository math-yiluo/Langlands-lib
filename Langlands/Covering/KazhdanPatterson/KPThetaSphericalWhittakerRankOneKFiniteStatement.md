# Rank one of the Whittaker coefficient on spherical compact-finite vectors

`KPThetaSphericalWhittakerRankOneKFiniteStatement` is the compact-finite form of
`KPThetaSphericalWhittakerRankOneStatement` (module
`Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneStatement`): the case of
`KPThetaSemilocalWhittakerRankOneKFiniteStatement` in which the vectors involved are spherical at
the finite places outside `S`. It comes from the proof of Theorem II.2.5 (b) of Kazhdan and
Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.2, p. 126, with the archimedean
uniqueness recalled on p. 123). The module states the result and does not prove it.

## The section domain

As in `KPThetaSemilocalWhittakerRankOneKFiniteStatement`, the domain of inducing sections is the
submodule `kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω` (module
`KPCoverBorelAutomorphy`) of `𝓕₀(ω) = kpEisensteinSections …`: the sections whose right
translates under the preimage of the archimedean standard compact subgroup span a
finite-dimensional space. It is used for the chamber identity of `Eis`, the meromorphy of
`ν ↦ Eis ν f g`, the set argument of `IsKPExceptionalResidue` and the space
`V_θ = span (θ '' kpArchimedeanFiniteEisensteinSections …)`. The statement does not assume that
right translation by arbitrary elements of the cover preserves the submodule.

Every other binder, in the same order, and the conclusion are those of
`KPThetaSphericalWhittakerRankOneProperties`.

## The statement

`KPThetaSphericalWhittakerRankOneKFiniteProperties` asserts that there is a linear form `L` on
`KPRealizationTensorSpace R = ⊗_{v ∈ S} V(R v)` with the following property. Let `T` be a linear
map from `⊗_{v ∈ S} V(R v)` to `D.cocycle.Extension → ℂ` with every `T y` in `V_θ`, intertwining
the action of the local cover at each `v ∈ S` on the factor at `v` with right translation by
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`. Assume in addition:

1. every `T y` is right invariant under `D.liftedLevelAway (Sum.inl '' S)`, the image in the
   adelic cover (module `AdelicLevelNeighborhoods`) of the families lying in the lifted levels
   `D.liftedLevel v` at every place and trivial at the places of `S`;
2. `e` is an element of the adelic cover with `D.placeCoordinate (.inl v) e = 1` for `v ∈ S`
   and `D.placeCoordinate (.inl v) e ∈ adelicTameLinearLevel kpNumberFieldIntegralRings
   (kpNumberFieldTamePlaces n) (r + 1) (.inl v)` for every finite place `v ∉ S`.

Then there is `c' : ℂ` with

`borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily …) ψ (T y) e = c' * L y`

for every `y`. The scalar `c'` depends on `T` and `e`; the form `L` does not.

`KPThetaSphericalWhittakerRankOneKFiniteStatement` asserts these properties for every number
field `K` with `CompactSpace (AdeleQuotient K)` and every choice of the cover data, with the
quantifiers of `KPThetaSphericalWhittakerRankOneStatement`.

Since `S` contains the finite places dividing `n`, the group in (1) is the lift of
`∏_{v ∉ S finite} GL_{r+1}(𝒪_v)`, the levels at the archimedean places being trivial, and (2) asks
that `e` have integral coordinates at the finite places outside `S`.

## Relation to the source

In the decomposition `V_θ = V_{θ,S} ⊗ V^S` of Kazhdan and Patterson, a map `T` as above is
`y ↦ y ⊗ m` for one `m ∈ V^S` fixed by `∏_{v ∉ S finite} K_v`, so `m` is the tensor product of the
spherical vectors at the finite places outside `S` with a vector of the archimedean component.
Condition (2) makes right translation by `e` preserve this subspace. The Whittaker functionals on
it are therefore those of the archimedean component, which form a line by the uniqueness recalled
on p. 123 (from Theorems I.3.5 and I.6.5), and the argument of p. 126 gives
`W(T y)(e) = ⟨λ_S, y⟩ · ⟨λ_∞, e · m⟩`. The statement is the assertion with `L = λ_S`, for the
residues of compact-finite sections.

## Relation to `KPThetaSemilocalWhittakerRankOneKFiniteStatement`

The statement has the conclusion of `KPThetaSemilocalWhittakerRankOneKFiniteStatement` under the
two additional hypotheses (1) and (2). The module
`Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteReduction` proves the
general case from this one, together with `KPThetaFiniteComponentKFiniteStatement` and
`KPExceptionalResidueKFiniteStatement`
(`kpThetaSemilocalWhittakerRankOneKFinite_of_inputs`).
