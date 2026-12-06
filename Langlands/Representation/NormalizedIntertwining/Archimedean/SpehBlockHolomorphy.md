# Holomorphy of the archimedean normalized intertwining operators for Speh blocks

## Statement

`SpehBlockHolomorphyStatement` is the conjunction of
`SpehBlockHolomorphyFor ℝ realParameterSystem` and
`SpehBlockHolomorphyFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its parameter
system `S`, `SpehBlockHolomorphyFor F S` says the following. Let `a ∈ Fˣ` and let
`J_1, …, J_m` be blocks of a block shape `B` of `N` such that for every `k` the block `J_k`
is MW's Speh representation `J(δ_k, -c_k/2, c_k/2)`
(`IsSegmentQuotient (J k) δ c hd h (-c/2)`) for an irreducible admissible discrete series
`δ_k` of `GL_{d_k}(F)` in the sense of MW §I.3 (`IsDiscreteSeriesBlock S δ t` for some `t`)
and some `c_k ≥ 0`, `(c_k + 1) d_k` being the size of the `k`-th block of `B`. Let
`t ∈ ℂ^m` with `Re(t_k - t_l) > -1` for all `k < l`. Then for every `σ ∈ S_m` the
normalized operator `N(σ, J, ·)` for the additive character `ψ_a` is holomorphic at `t`
(`IsNormalizedHolomorphicAt S a`) and every value `A` of it at `t`
(`IsNormalizedValue S a`) is nonzero.

`IsSegmentQuotient (J k) δ c hd h (-c/2)` says that the `(𝔤, K)`-module of `J_k` is
irreducible and admissible and is a quotient of the `K`-finite functions of
`δ[c/2] × δ[c/2 - 1] × ⋯ × δ[-c/2]`. For a discrete series `δ` this induced
representation is a standard module and `J_k` is its Langlands quotient, MW's
`J(δ, -b, b)` with `b = c/2` (§I.5, printed p. 612).

The blocks, segment quotients, holomorphy and values, and the operators `N(σ, J, t)` are
those of the modules `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.10, Proposition and its proof, printed pp. 639–640. MW write an irreducible
  unitary representation as `J(δ_1, -b_1, b_1)[v_1] × ⋯ × J(δ_k, -b_k, b_k)[v_k]` with
  `-1/2 < v_i < 1/2` and put `e(π) = 2 inf_i (1/2 - |v_i|)`; the Proposition says that
  `N(σ, π, ·)` is holomorphic at `s` and `N(σ, π, s) ≠ 0` when `Re(s_i - s_j) > -inf_h e(π_h)`
  for all `i < j`. A Speh representation `J(δ, -b, b)` is presented with the single
  exponent `v = 0`, so `e(J) = 1`, and the Proposition for blocks that are Speh
  representations is this statement.
- In MW's proof the Speh pieces are placed in the situation of Lemma I.8 (§I.8, printed
  pp. 633–634): the operator `N(σ', J, ·)` is the operator of Lemma I.8 (i), and
  Lemma I.8 (ii) gives its holomorphy and nonvanishing once condition (P) of §I.8 is
  checked; MW check (P) from the bound on `Re(s_i - s_j)`, which for Speh blocks reads
  `Re(s_i - s_j) > -1` (p. 639, last paragraph, to p. 640). MW's §I.8 and §I.10 treat
  archimedean and non-archimedean `F` alike.

## Remarks

- The Library's `UnitaryHolomorphyStatement` (MW Proposition I.10 for `F = ℝ` and `ℂ`)
  assumes blocks presented as products of Speh representations twisted by exponents
  `|v_l| < 1/2`, together with unitarizability of the blocks; this statement treats blocks
  that are Speh representations, with the bound `ε = 1`, and does not assume
  unitarizability.
- MW's §I.11 Proposition, which generalizes Lemma I.8 from square-integrable to generic
  unitary representations, is stated for `F = ℝ` and `ℂ` in the Library as
  `SegmentDiagramStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram`).
- The module `Langlands.Representation.NormalizedIntertwining.SpehBlockHolomorphy` states
  the same property for `p`-adic fields.
- This module states the property and does not prove it.
