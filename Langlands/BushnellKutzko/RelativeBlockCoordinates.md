# Block coordinates of a lattice chain normalized by a field extension

The module `Langlands.BushnellKutzko.RelativeBlockCoordinates` (namespace
`Langlands.BushnellKutzko.RelativeSplitting`) shows that lifts of bases of the layers of a
lattice chain normalized by a finite extension `E/F` are block coordinates of the chain in
the sense of `Langlands.BushnellKutzko.BlockCoordinates`.

## Mathematical context

Let `F` be a nonarchimedean local field, `E/F` a finite extension acting on `V`, and
`𝓛 = (L_t)` an `𝔬_F`-lattice chain normalized by `E^×` (hypothesis `hL`). The chain
`𝓒 = 𝓛.subfieldChain E hL` over `𝔬_E = subfieldIntegers F E` has period `e`. In
Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
(5.5.1)–(5.5.3) (printed p. 181), an `E`-basis `v_1, …, v_R` of `V` adapted to the
`𝔬_E`-lattice chain of a minimal order `𝔅_m` contained in the order `𝔅` of `𝓒` is chosen;
then, for `0 ≤ i ≤ e − 1`, `L_i` is the `𝔬_E`-span of
`v_1, …, v_{d(i)}, π_E v_{d(i)+1}, …, π_E v_R` with `d(i) = dim_{k_E}(L_i / L_e)`, and the
basis is then regrouped into `e` blocks. The vectors `v_j` with `d(i+1) < j ≤ d(i)` lie in
`L_i` and their classes form a `k_E`-basis of `L_i / L_{i+1}`. Conversely, the module
`Langlands.BushnellKutzko.RelativeSplittingLifts` shows that any lifts `v_{i,k} ∈ L_i` of
`k_E`-bases of the layers `L_i / L_{i+1}`, `0 ≤ i < e`, form such a basis: `L_t` is the
direct sum of the `𝔭_E^n v_{i,k}` with `n` least such that `i + e n ≥ t` (theorem
`mem_lattice_iff_repr`). This module repackages that description as a `BlockCoordinates`
structure.

## Definitions

- `coordSet F e ϖ m : Set E`: the elements `a ϖ ^ n` with `a ∈ 𝔬_E`, `n ∈ ℤ` and `m ≤ e n`.
  For a uniformizer `ϖ` of `𝔬_E` this is `𝔭_E ^ ⌈m/e⌉`.

## Statements

`exists_blockCoordinates`: let `e` be the period of `𝓒`, `b i` bases (indexed by `Fin f`) of
the layers `L_i / L_{i+1}` of `𝓒` for `0 ≤ i < e`, `v i k ∈ L_i` vectors whose classes are
`b i k`, and `ϖ` an irreducible element of `𝔬_E`. Then there is
`X : BlockCoordinates 𝓛 E e f` with `X.basis (i, k) = v i k` for all `i, k` and `X.ϖ = ϖ`.
The statement records only the basis and the scalar of `X`; the coordinate sets of the `X`
constructed in the proof are `coordSet F e ϖ`.

## Proof

`exists_basis_of_lifts` (in `RelativeSplittingLifts`) gives an `E`-basis `B` with
`B (i, k) = v i k` that splits `𝓛`, with `B (i, k)` of index `i`. `mem_lattice_iff_repr` gives
the coordinate description of `L_t`, which is the field `mem_lattice_iff` with
`C = coordSet F e ϖ`. The remaining axioms are elementary:

- `0 ∈ C m`: take `a = 0`;
- `ϖ ^ q c ∈ C (m + e q) ↔ c ∈ C m`: shift the exponent `n` by `q`;
- `C m ⊆ C (m + 1)` for `e ∤ m`: `m ≤ e n` and `m ≠ e n` give `m + 1 ≤ e n`;
- `1 ∈ C 0`: take `n = 0`, `a = 1`;
- `1 ∉ C 1`: `1 = a ϖ ^ n` with `1 ≤ e n` forces `n ≥ 1`, and then `ϖ` would be a unit.
