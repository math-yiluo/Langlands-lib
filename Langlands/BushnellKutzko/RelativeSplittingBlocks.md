# Block-diagonal integral units in an adapted splitting basis

The module `Langlands.BushnellKutzko.RelativeSplittingBlocks` (namespace
`Langlands.BushnellKutzko.RelativeSplitting`) continues
`Langlands.BushnellKutzko.RelativeSplittingAdapted`. Let `F` be a nonarchimedean local field,
`E/F` a finite field extension acting on `V`, `𝔬_E = subfieldIntegers F E` with residue field
`k_E`, and `w` an `E`-basis of `V` indexed by `Fin f × Fin e`; the second coordinate is the
block. For a lattice chain `𝓛` normalized by `E^×`, `ν(v) = 𝓛.index hπ v` is the index.

Comparison with the source: suppose `w` is an adapted splitting basis of `𝓛`, that is,
`w` splits `𝓛` and `ν(w (a, i)) = i`. Let `V^i` be the `E`-span of the block `i` and `𝔅` the
principal `𝔬_E`-order of `𝓛`. The block-diagonal matrices in `w` with blocks in
`GL_f(𝔬_E)` are then the elements of the group `𝔐(𝔅)^× = ∏_i (𝔅^i)^×` of Bushnell–Kutzko,
*The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`, (5.5.1)–(5.5.3), printed
pp. 181–182 (PDF page = printed page + 12), for the decomposition `V = ⊕_i V^i`. The module
writes these elements as `blockUnit w Y`. The comparison needs adaptedness. In a basis that
only splits `𝓛`, an integral permutation inside one block that exchanges two vectors of
different index need not preserve `𝓛`. Accordingly, the results that place `blockUnit w Y`
in the unit group of the order assume that the index is constant on blocks
(`blockUnit_mem_endFiltration_zero`) or that `w` is adapted (`blockUnit_mem_unitFiltration`).

## Results

- `blockEnd w : (Fin e → Matrix (Fin f) (Fin f) 𝔬_E) →+* Module.End E V`: the ring
  homomorphism sending a family `Z` to the `E`-linear endomorphism with matrix
  `Matrix.blockDiagonal (Z i)` in the basis `w` (`blockEnd_apply`).
- `blockEnd_mem_endFiltration`: let `w` split `𝓛`. If `ν(w (c, i)) + s ≤ ν(w (a, i))` at
  every nonzero entry `(a, c)` of every block `Z i`, then `blockEnd w Z` lies in
  `𝓛.endFiltration s`. This is `toLin_mem_endFiltration`, since entries in `𝔬_E` have
  nonnegative shift.
- `blockUnit w Y`: the unit of `End_E(V)` attached to a family `Y i ∈ GL_f(𝔬_E)`, with
  `blockUnit_val` and `blockUnit_inv_val`: its underlying endomorphism and that of its
  inverse are `blockEnd w` of the families `Y i` and `(Y i)⁻¹`.
- `blockUnit_mem_endFiltration_zero`: if `w` splits `𝓛` and `ν(w (a, i))` does not depend on
  `a`, then `blockUnit w Y` and its inverse lie in `𝓛.endFiltration 0`.
- `mem_order_subfieldChain`: an `E`-linear endomorphism in `𝓛.endFiltration 0` lies in the
  order of `𝓛.subfieldChain E hL`.
- `blockUnit_mem_unitFiltration`: for an adapted basis (`w` splits `𝓛` and
  `ν(w (a, i)) = i`), `blockUnit w Y` lies in `U = (𝓛.subfieldChain E hL).unitFiltration 0`,
  the `E`-linear units of the order of `𝓛`.
- `layerReduction_blockUnit` (**layer reduction of a block-diagonal unit**): for an adapted
  basis, with `e` the period of `𝓛.subfieldChain E hL`, and a layer reduction `φ` of `U` in
  bases `b i` of the layers,

  `φ(blockUnit w Y)_i = transition i · Ȳ_i · (transition i)⁻¹`,

  where `Ȳ_i ∈ GL_f(k_E)` is the residue of `Y i` and `transition i` is the change of basis
  of `Langlands.BushnellKutzko.RelativeSplittingAdapted`. This is
  `layerReduction_mul_transition` for the block-diagonal matrix.
