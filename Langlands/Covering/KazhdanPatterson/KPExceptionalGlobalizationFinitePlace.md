# The local cover at a finite place inside the adelic power center

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace` includes
the center of the covered diagonal torus of the local Kazhdan–Patterson cover at a finite place
`v` of a number field `K` into the covered power center `H̃_{n,𝔸} Z̃_𝔸` of the adelic cover, and
records the properties of this inclusion needed to compare a local central character at `v` with
the restriction of an adelic quasicharacter, as in the deduction of Corollary II.2.6, p. 127, of
Kazhdan and Patterson, *Metaplectic forms*.

Throughout, `D₀ = kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` is the restricted-product
cocycle datum of the adelic cover of `GL_r` over `K`, `σ_v = kpFinitePlaceLocalCocycle hζ v c hc ρ`
the local cocycle at `v` over the completion `F_v`, `H_v = kpFinitePlaceHilbertPairing hζ v` the
local Hilbert pairing, and `j_v = kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs` the inclusion
of the local cover into the adelic cover (the local embedding of `D₀` at `v` composed with the
inverse of `kpFinitePlaceCoverEquiv`). The hypothesis `hσ` says that `σ_v` restricted to the
diagonal torus is the torus pairing `torusPairing H_v c`.

## Declarations

- `heckeCharacter_onIdeles_kpPlaceIdeleInclusion_inl`: for a Hecke character `Ψ` and a unit `y` of
  the completion at `v`, `Ψ` at the idele of `y` (`kpPlaceIdeleInclusion (.inl v) y`) equals the
  component `Ψ.finiteComponent v` at `y`.
- `WeilHilbertSymbol.kpFinitePlaceHilbertPairing_radical`: `a ∈ F_v^×` pairs trivially with every
  `b` under `H_v` if and only if `a` is an `n`-th power.
- `WeilHilbertSymbol.kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding`: if `x` lies over
  the diagonal matrix `diag t` with `t : Fin r → F_v^×`, then `j_v x` lies over the adelic diagonal
  matrix whose entries are the ideles `kpPlaceIdeleInclusion (.inl v) (t i)`.
- `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_inl`: `j_v` carries the local coefficient `a`
  (an `n`-th root of unity of `F_v`) to the global coefficient
  `(kpFinitePlaceCoefficientEquiv hζ v).symm a`.
- `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_mem_kpPowerCenterPreimage`: under `hσ`, `j_v`
  sends every element of the center of the covered local torus
  `leviPreimage (singletons r) σ_v` into `kpPowerCenterPreimage D₀ c`.
- `WeilHilbertSymbol.kpFinitePlaceCenterToAdelic`: the resulting homomorphism from that center to
  `kpPowerCenterPreimage D₀ c`; `kpFinitePlaceCenterToAdelic_coe` unfolds it.
- `WeilHilbertSymbol.kpPowerCenterDeterminant_kpFinitePlaceCenterToAdelic`: the idelic determinant
  `kpPowerCenterDeterminant D₀ c` of the image of a central element `z` is the idele at `v` of its
  local determinant `kpTorusCenterDeterminant σ_v z`.
- `WeilHilbertSymbol.continuous_kpFinitePlaceCenterToAdelic`: when the lifted levels of `D₀` are
  open at almost all places and the local cover carries a topology (from local split data `Dv`)
  making `kpFinitePlaceCoverEquiv` a homeomorphism, the inclusion is continuous for the adelic
  topology `D₀.adelicTopology`.

## Proofs

The radical of `H_v` is computed from the radical of the global place pairing at `v`
(`kpNumberFieldPlacePairing_radical_inl`), which agrees with `H_v` through the injective
identification of coefficient groups (`kpNumberFieldPlacePairing_finite`,
`kpFinitePlaceCoefficientEquiv`).

The projection of `j_v x` is computed by `kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits`,
after `kpFinitePlaceCoverEquiv_right` identifies the matrix under the preimage of `x` with the
matrix under `x`. The coefficient statement follows from `kpFinitePlaceCoverEquiv_inl` and
`RestrictedProductCocycleData.localEmbedding_inl`.

An element of the center of the covered local torus lies over a diagonal matrix `diag t` with `t`
in `torusScalarPowerSubgroup c n r` (`exists_right_eq_of_mem_center`, using that `H_v` is skew,
that the `n`-th roots of unity of `F_v` have order dividing `n`, and the radical computed above).
Its image therefore lies over the diagonal matrix of ideles of `t i`. This tuple is in the adelic
`torusScalarPowerSubgroup`: a private lemma of the module shows that a homomorphism `f : U →* W`
of commutative groups carries a tuple in `torusScalarPowerSubgroup c n r` (a scalar `δ` with
`b^n = δ^{r-1+2rc}` times `n`-th powers) to a tuple in the same subgroup over `W`. Hence it is in
`kpPowerCenterImage K r n c`. With the same `t`, the idelic determinant of the image is
`∏ i, kpPlaceIdeleInclusion (.inl v) (t i)` (`det_diagonalMatrixUnits`), and the local determinant
is `∏ i, t i` (`det_diagonalUnits_eq_prod`); `map_prod` compares them.

For continuity, the inverse of `kpFinitePlaceCoverEquiv` is continuous because the map is open
(`Equiv.continuous_symm_iff` with `IsHomeomorph.isOpenMap`), and the local embedding of `D₀` is
continuous (`RestrictedProductCocycleData.continuous_localEmbedding`); the inclusion is the
composite of these with the subtype inclusions.

## Source

Kazhdan and Patterson, *Metaplectic forms*, Section II.1, p. 107 (the covered power center
`H̃_{n,𝔸} Z̃_𝔸`, whose local components lie in the local groups, and its quasicharacters) and
p. 113 (exceptional quasicharacters). Theorem II.2.1, p. 118, identifies the local components of
the representation attached to a global exceptional quasicharacter, and the deduction of
Corollary II.2.6, p. 127, compares the component at one place with a given local exceptional
representation. The inclusion of the local center at `v` and its properties are derived here; the
source uses them without separate statements.
