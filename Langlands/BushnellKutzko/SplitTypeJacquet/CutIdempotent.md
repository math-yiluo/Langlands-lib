# The idempotent of a cut of the layers of a lattice chain

Module `Langlands.BushnellKutzko.SplitTypeJacquet.CutIdempotent`.

## Corners

- `offDiagonal_mem_of_jump`: let `ε` be an endomorphism preserving every lattice of a chain
  `L`, such that at each step `L_i ⊇ L_{i+1}` either `ε` or `1 - ε` maps `L_i` into `L_{i+1}`.
  Then for every `x` in the order of `L` the corners `ε x (1 - ε)` and `(1 - ε) x ε` lie in
  `End¹(L)`, the radical of the order.

## The cut projection

`L` is a lattice chain over the integers of a local field `K`, with bases `b i` of its layers
over one period, a uniformizer `ϖ`, and an enumeration `ν` of the basis vectors;
`coordBasis L b hϖ ν` is the resulting basis of `V` adapted to the chain.

- `cutIndicator` and `cutIdem L b hϖ ν j`: the projection onto the span of the adapted basis
  vectors whose layer index is less than `j`, as a diagonal matrix. `coordBasis_repr`,
  `repr_cutIdem` and `cutIdem_apply_basis` give its coordinates;
  `isIdempotentElem_cutIdem`: it is idempotent.
- `mem_lattice_iff_coord`: for `0 ≤ i ≤ e`, a vector lies in `L_i` if and only if all its
  coordinates are integral and those in layers before `i` lie in the maximal ideal.
- For `i` in one period: `cutIdem_mem` (the projection preserves `L_i`),
  `sub_cutIdem_mem_succ` (for `i < j` the complement maps `L_i` into `L_{i+1}`),
  `cutIdem_mem_succ` (for `j ≤ i` the projection maps `L_i` into `L_{i+1}`).
- `sub_cutIdem_mem_of_zero`: the complement maps `L_0` into `L_j`.
  `inv_smul_cutIdem_mem`: `ϖ⁻¹` times the projection maps `L_j` into `L_0`.
- `mapsTo_of_emod`: a linear map sending `L_{i₀}` into `L_{i₀+n}` for the residue `i₀` of `i`
  modulo the period sends `L_i` into `L_{i+n}`. With it, `cutIdem_mem_lattice` (the projection
  preserves every `L_i`) and `cutIdem_jump` (the single-jump hypothesis of
  `offDiagonal_mem_of_jump` at every `i`).

## The cut of a centralizer chain

`𝓛` is a chain over `𝒪[F]` normalized by `Eˣ` with cuspidal layer data `a` on its relative
chain.

- `cutE j` is `cutIdem` for the centralizer chain with the bases of `a`; `cutF j` is its
  restriction of scalars to `F`. `cutF_apply`, `isIdempotentElem_cutF`, `cutF_smul` (it
  commutes with `E`), `cutF_mem_lattice`, `cutF_mem_order` (it lies in the order of `𝓛`).
- `cutF_offDiagonal`: for `x` in the order `𝔄` of `𝓛`, both off-diagonal corners of `x` with
  respect to `cutF j` lie in the radical of `𝔄`.
- `inv_smul_corner_mem`: let `j ≤ e`, the period of the centralizer chain, `ε = cutF j`, and
  `Y ∈ 𝔄` with `Y ε = 0` and `ε Y = Y`. Then `v ↦ ϖ_E⁻¹ Y v` maps `L_0` into itself: `Y`
  maps `L_0` into the part of `L_j` in the image of `ε`, which is divisible by `ϖ_E` in `L_0`.
- `cutF_ne_zero` (for `0 < j`) and `cutF_ne_one` (for `j < e`).

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). Lattice chains and the lattices `End^n(L)` are (1.1.1)–(1.1.2), printed pp. 20–21
(PDF pp. 32–33). The decomposition `V = W₁ ⊕ W₂` by a splitting of `L_0` adapted to the chain
is in the proof of (8.3.3), printed p. 293 (PDF p. 305), for a chain of relative period two;
`cutE j` is the projection onto the first summand for the cut at `j` of a chain of any
relative period. In the proof of (8.3.10), printed pp. 294–295 (PDF pp. 306–307), the book
uses the opposite corner: with `U'^- = 1 + N^-`, it chooses the maximal order
`𝔅_M = (𝔬_E 𝔭_E; 𝔭_E⁻¹ 𝔬_E) ⊇ 𝔅'` displayed on p. 295, lets `𝔄_M` be the hereditary
`𝔬_F`-order defined by the same lattice chain, and reads off `𝔄' ∩ N^- ⊆ ϖ_E 𝔄_M = rad(𝔄_M)`
from the block matrix picture. `inv_smul_corner_mem` is the analogous estimate for the upper
corner of the cut at `j` of the given chain, stated at the lattice `L_0`. The coordinate proofs
here are internal to the Library.
