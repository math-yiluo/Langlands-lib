# Rank one of the Whittaker coefficient at `S` on compact-finite sections

`KPThetaSemilocalWhittakerRankOneKFiniteStatement` is the compact-finite form of
`KPThetaSemilocalWhittakerRankOneStatement` (module
`Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneStatement`), the uniqueness
assertion in the proof of Theorem II.2.5 of Kazhdan and Patterson (*Metaplectic forms*, Publ.
Math. IHÉS 59, 1984, §II.2, p. 126). The module states the result and does not prove it.

## The section domain

The only change from `KPThetaSemilocalWhittakerRankOneProperties` is the domain of inducing
sections. There it is `kpEisensteinSections D c σ … ω`, the space `𝓕₀(ω)` of sections of the
induced representation. Here it is its submodule

`kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω` (module `KPCoverBorelAutomorphy`),

the sections `f ∈ 𝓕₀(ω)` whose right translates under the preimage in the cover of the
archimedean standard compact subgroup `kpArchimedeanCompact K (r + 1)` span a finite-dimensional
space (`mem_kpArchimedeanFiniteEisensteinSections`). The same submodule is used in
`KPThetaFiniteComponentKFiniteProperties` and, through that membership criterion, in
`KPExceptionalResidueKFiniteProperties`.

The submodule is used in four places:

1. the chamber identity: for `ν` with `l + Re ν` dominant, every `f` in the submodule and every
   flat family `F` through `f`, `Eis ν f = kpEisensteinSeries D σ (F ν)`;
2. the meromorphy of `ν ↦ Eis ν f g` on `U`, for every `f` in the submodule and every `g`;
3. the set argument of `IsKPExceptionalResidue`, so that `θ f` is the iterated residue of
   `Eis · f` at the exceptional point for `f` in the submodule;
4. the space `V_θ`, the span of `θ` applied to the submodule, in which every `T y` lies.

The statement does not assume that right translation by arbitrary elements of the cover preserves
the submodule.

## Everything else is unchanged

The ambient function types `D.cocycle.Extension → ℂ`, the universe, the data `K`, `n`, `hζ`, `r`,
`c`, `hc`, `ρ`, `J`, `hJ`, `s`, `hs`, `hcoeff`, `hTor`, the topologies, `hOpen`, `hπ`, `ε`, `hε`,
the rational lift `σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift …`, the characters `ω`,
`l`, `χ`, `Λ`, hypothesis (b) of Theorem II.2.5 at the finite places `v` with `|n|_v = 1`, the
finite set `S` of finite places containing every finite place `v` with `|n|_v ≠ 1`, the
realizations `R v` for `v ∈ S`, the character `ψ` and the conclusion are those of
`KPThetaSemilocalWhittakerRankOneProperties`. The binders of
`KPThetaSemilocalWhittakerRankOneKFiniteProperties` are those of
`KPThetaSemilocalWhittakerRankOneProperties`, in the same order.

## The statement

`KPThetaSemilocalWhittakerRankOneKFiniteProperties` asserts that there is a linear form `L` on
`KPRealizationTensorSpace R = ⊗_{v ∈ S} V(R v)` such that for every linear map
`T : ⊗_{v ∈ S} V(R v) → (D.cocycle.Extension → ℂ)`

- with every `T y` in `V_θ`, and
- intertwining the action `kpRealizationTensorRep R v` of the local cover at each `v ∈ S` with
  right translation by `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`,

and every `e` in the adelic cover with `D.placeCoordinate (.inl v) e = 1` for `v ∈ S`, there is
`c' : ℂ` with

`borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily …) ψ (T y) e = c' * L y`

for every `y`. The form `L` depends only on `R` and `ψ`, not on `T` or `e`.

`KPThetaSemilocalWhittakerRankOneKFiniteStatement` asserts these properties for every number field
`K` with `CompactSpace (AdeleQuotient K)` and every choice of the cover data, with the quantifiers
of `KPThetaSemilocalWhittakerRankOneStatement`.

## Relation to the source

On p. 126 Kazhdan and Patterson write `V_θ = V_{θ,S} ⊗ V^S` and show that the Whittaker
coefficient of `y ⊗ m` at a point trivial at `S` is `⟨λ_S, y⟩` times a functional of `m`, using
the one-dimensionality of the local Whittaker functionals outside `S` (hypothesis (b)) and at the
archimedean places. `L` is `λ_S`. The statement here makes that assertion for the residues of
compact-finite sections. Its hypotheses on `Eis` and `θ` are weaker and its space `V_θ` is
smaller than those of `KPThetaSemilocalWhittakerRankOneStatement`, so neither statement is a
formal consequence of the other; this module derives neither from the other.

## Related modules

- `Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteStatement` states
  the case of vectors spherical away from `S`.
- `Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteReduction` proves
  `KPThetaSemilocalWhittakerRankOneKFiniteStatement` from `KPThetaFiniteComponentKFiniteStatement`,
  `KPExceptionalResidueKFiniteStatement` and `KPThetaSphericalWhittakerRankOneKFiniteStatement`.
  It does not prove these three inputs.
