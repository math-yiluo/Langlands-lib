# Cartan decomposition of the centralizer units for a maximal order

The module `Langlands.BushnellKutzko.MaximalCentralizerCartan` proves the Cartan decomposition
`B^× = U(𝔅) D U(𝔅)` for a pure stratum `[𝔄, n, r, β]` whose lattice chain has period
`e(F[β] | F)`, so that `𝔅 = 𝔄 ∩ B`, `B = End_{F[β]}(V)`, is a maximal `𝔬_{F[β]}`-order. Here
`D` consists of the elements acting diagonally, by powers of a fixed uniformizer of `F[β]` with
antitone exponents, on an `F[β]`-basis extending a basis of the zeroth lattice over
`𝔬_{F[β]}`. The decomposition is first proved for any lattice chain of period one over a
discrete valuation ring, then transported along the chain over `𝔬_E` attached to a subfield `E`
normalizing the chain.

## Results

### Discrete valuation rings

- `exists_valuation_isUniformizingElement hπ`: for an irreducible element `π` of a discrete
  valuation ring `O` with fraction field `K`, the valuation of the maximal ideal of `O` on `K`
  has `O` as its ring of integers and the image of `π` as a uniformizing element.
- `integralRange_eq_integralMatrices hv n`: for a valuation `v` with integers `O`, the group
  `GeneralLinear.Iwasawa.integralRange v n` of the Cartan decomposition of
  `Langlands.Group.GL.CartanProof` is the group of invertible `n × n` matrices over `K` with
  entries in `O` whose inverse also has entries in `O`.

### Lattice chains of period one (namespace `LatticeChain`)

- `exists_basis_latticeZero L`: the zeroth lattice of a lattice chain over a discrete valuation
  ring has a finite basis.
- `exists_cartan_periodOne L hL a hπ y`: let `L` be a lattice chain of period one over a
  discrete valuation ring `O`, `a` a basis of `L.lattice 0` and `π` an irreducible element of
  `O`. Every automorphism `y` of `V` is `k₁ d k₂` with `k₁, k₂ ∈ L.unitFiltration 0` and `d`
  acting on the extended basis `L.extendedBasis a` by `d (a j) = π^{λ j} a j`, for an antitone
  `λ : Fin n → ℤ`.
- `subfieldChain_period_eq_one L E hE hper`: if a field `E` normalizes `L` (every `a ∈ E^×`
  stabilizes the chain) and `L.period = e(E | F)`, then the chain `L.subfieldChain E hE` of the
  same lattices viewed over `𝔬_E` has period one.
- `exists_subfield_cartan L E hE hper a hϖ y`: in the situation of the previous item, for an
  `𝔬_E`-basis `a` of the zeroth lattice and a uniformizer `ϖ` of `𝔬_E`, every `E`-linear
  automorphism `y` of `V` is `k₁ d k₂`, where `k₁, k₂` are `E`-linear and lie in
  `L.unitFiltration 0` after restriction of scalars, and `d` acts on the extended `E`-basis by
  `d (a j) = ϖ^{λ j} a j` with `λ` antitone.

### Strata

- `Stratum.exists_centralizer_cartan S hS hper`: let `S = [𝔄, n, r, β]` be a pure stratum with
  `S.chain.period = e(F[β] | F)` and put `E = F[β]` (the Library's `elementAlgebra S.b`). For
  every `𝔬_E`-basis `a` of the zeroth lattice, viewed over `𝔬_E`, and every uniformizer `ϖ` of
  `𝔬_E`, every `y` in the centralizer unit group `centralizerUnitGroup S.b = B^×` is
  `k₁ d k₂` with `k₁, k₂ ∈ U(𝔅)` (the Library's `relativeUnitFiltration S.chain S.b 0`) and `d`
  the restriction of scalars of an `E`-linear automorphism acting by `d (a j) = ϖ^{λ j} a j`
  on the `E`-basis extending `a`, `λ` antitone.

## Proof

`exists_valuation_isUniformizingElement`: the valuation of the maximal ideal `p` of `O` takes
values `≤ 1` on `O` and every element of `K` of valuation `≤ 1` comes from `O`
(`IsDiscreteValuationRing.exists_lift_of_le_one`). The value at `π` is `exp (-1)` because `π`
generates `p`, and every nonzero `x` has value `exp (log (v x))`, a power of `exp (-1)`.

`exists_cartan_periodOne`: the multiplicative equivalence `L.matrixEquiv a` of the module
`Langlands.BushnellKutzko.PeriodOneLatticeCoordinates` identifies the automorphisms of `V` with
`GL_n(K)` by the extended basis, and for a chain of period one it identifies
`L.unitFiltration 0` with the integral invertible matrices (`matrixEquiv_mem_integral_iff`).
The matrix Cartan decomposition `GeneralLinear.Cartan.exists_cartan` for the valuation of
`exists_valuation_isUniformizingElement` writes the image of `y` as `K₁ · torus(π, λ) · K₂`,
with `K₁, K₂ ∈ integralRange`, which is the integral matrix group by
`integralRange_eq_integralMatrices`. Transporting back gives `k₁`, `k₂` and the diagonal `d`.

`subfieldChain_period_eq_one`: for a uniformizer `ϖ` of `𝔬_E`, the Library theorems
`fieldShift_uniformizer_mul_ramification` and `subfieldChain_period_eq_shift` give
`period(L over 𝔬_E) · e(E | F) = L.period`. With `L.period = e(E | F) > 0`, cancelling gives
period one.

`exists_subfield_cartan`: `exists_cartan_periodOne` for the chain over `𝔬_E`; its lattices
are those of `L` (`mem_subfieldChain_lattice`), so its units are the `E`-linear units of
`L.unitFiltration 0` (`mem_unitFiltration_restrictScalars_iff`).

`Stratum.exists_centralizer_cartan`: purity makes `F[β]` a field normalizing the chain; the
period hypothesis is `L.period = e(E | F)`. Every element of `B^×` is the restriction of scalars
of an `E`-linear automorphism (`relativeEndUnits_range_eq_centralizer`), to which
`exists_subfield_cartan` applies; the factors `k₁`, `k₂` are again in `B^×`, hence in `U(𝔅)`.

## Relation to the literature

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`, proof of Proposition (5.2.7), printed
pp. 170–171 (PDF page = printed page + 12): for `𝔅` a maximal order they identify `𝔅` with
`M(R, 𝔬_E)` by a basis and replace an element `y ∈ B^×` by a representative of its
`(U(𝔅), U(𝔅))`-double coset of the form (5.2.8), `y = diag(π_E^{a_1}, …, π_E^{a_R})` with
`a_1 ≥ … ≥ a_R`. `Stratum.exists_centralizer_cartan` is this reduction, with an arbitrary
uniformizer and basis.
