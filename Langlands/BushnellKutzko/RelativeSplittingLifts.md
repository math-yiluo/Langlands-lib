# Lifts of layer bases as splitting bases

The module `Langlands.BushnellKutzko.RelativeSplittingLifts` (namespace
`Langlands.BushnellKutzko.RelativeSplitting`) continues
`Langlands.BushnellKutzko.RelativeSplittingBlocks`. Let `F` be a nonarchimedean local field,
`E/F` a finite field extension acting on `V`, and `𝓛 = (L_t)` an `𝔬_F`-lattice chain in `V`
normalized by `E^×`. Write `𝓒 = 𝓛.subfieldChain E hL`, of period `e` over
`𝔬_E = subfieldIntegers F E`, with residue field `k_E`, `U = 𝓒.unitFiltration 0` for the
`E`-linear units of the order of `𝓛`, and let `b i` be bases indexed by `Fin f` of the layers
`L_i / L_{i+1}`, `0 ≤ i < e`. The index of a nonzero vector `x` is the largest `t` with
`x ∈ L_t` (`LatticeChain.index`, `LatticeChain.mem_iff_le_index`).

Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`, (5.5.1)–(5.5.3), printed
p. 181 (PDF page = printed page + 12), choose an `E`-basis of `V` adapted to the
`𝔬_E`-lattice chain of a minimal order contained in the order of `𝓒`, so that every lattice
`L_i` is the `𝔬_E`-span of multiples of the basis vectors by powers of `π_E`, and group it
into blocks. This module
shows that any lifts to `L_i` of prescribed `k_E`-bases of the layers `L_i / L_{i+1}` give an
`E`-basis of `V` of this kind.

## Results

- `smul_mem_shift`: a nonzero scalar `a ∈ E` maps `L_i` into `L_{i + s(a)}`, where
  `s(a) = StratumEquivalence.shift 𝓛 hL a`.
- `unit_apply_mem_iff`: for `g ∈ U`, `g x ∈ L_t` if and only if `x ∈ L_t`.
- `exists_unit_of_lifts` (**lifts of the layer bases**): with `e` the period of `𝓒`, let `w` be
  an adapted splitting basis of `𝓛` (an `E`-basis of `V` indexed by `Fin f × Fin e`, splitting
  `𝓛`, with `w (a, i)` of index `i`), and let `v i a ∈ L_i` have class `b i a` in
  `L_i / L_{i+1}`. Then some `g ∈ U` satisfies
  `g (w (a, i)) = v i a` for all `a, i`.
  Proof: lift the inverse of `transition i` to `Y i ∈ GL_f(𝔬_E)` and let `u₀` be the
  block-diagonal unit `blockUnit w Y`. Then `u₀ (w (c, i)) = ∑_a (Y i) a c • w (a, i)` has
  class `b i c`, so `v i c - u₀ (w (c, i)) ∈ L_{i+1}`. Let `h` be the `E`-linear map with
  `h (w (c, i)) = u₀⁻¹ (v i c) - w (c, i) ∈ L_{i+1}`. For `x ∈ L_t`, write
  `h x = ∑ r • h (w (c, i))` over the coordinates `r` of `x`. A zero coordinate `r = 0`
  contributes `0 ∈ L_{t+1}`. For `r ≠ 0`, the term `r • w (c, i)` of `x` lies in `L_t`
  (`repr_smul_mem`), so `t ≤ i + s(r)` (`smul_mem_iff`; both are in
  `Langlands.BushnellKutzko.RelativeSplittingCoordinates`), and
  `r • h (w (c, i)) ∈ L_{i+1+s(r)} ⊆ L_{t+1}` (`smul_mem_shift`). Hence
  `h ∈ 𝓒.endFiltration 1`, and `1 + h` is a unit of the first unit subgroup
  (`LatticeChain.exists_mem_unitFiltration`). Take `g = u₀ (1 + h)`.
- `exists_basis_of_lifts` (**lifts form a splitting basis**): with `e` the period of `𝓒`, for
  vectors `v i k ∈ L_i` with class `b i k` there is an `E`-basis `B` of `V` indexed by
  `Fin e × Fin f` with `B (i, k) = v i k`, `Splits E 𝓛 B`, and `B (i, k)` of index `i`.
  Proof: take an adapted splitting basis `w` (`exists_adaptedBasis`) and the unit `g` of
  `exists_unit_of_lifts`; `B` is the image of `w` under `g`, and a unit of the order
  preserves the lattices in both directions.
- `mem_lattice_iff_repr` (**the lattices in a basis of lifts**): with `e` the period of `𝓒`
  (hypothesis `he`; the criterion fails for other values of `e`), for an `E`-basis `B` of `V`
  splitting `𝓛`, indexed by `Fin e × Fin f` with `B (i, k)` of index `i`, an irreducible
  `ϖ ∈ 𝔬_E` and `t ∈ ℤ`,

  `x ∈ L_t ↔ ∀ i k, ∃ (n : ℤ) (a : 𝔬_E), t ≤ i + e * n ∧ B.repr x (i, k) = a * ϖ ^ n`.

  That is, `L_t` is the direct sum of the lattices `𝔭_E^n · B (i, k)` with `n` least such
  that `i + e n ≥ t`. Proof: by `mem_lattice_iff`, `x ∈ L_t` if and only if every term
  `r • B (i, k)`, `r = B.repr x (i, k)`, lies in `L_t`. A zero coordinate gives a term `0` in
  `L_t`, and it is `0 · ϖ^n` with `n = max t 0`, for which `t ≤ i + e n` as `e > 0`. For
  `r ≠ 0`, `smul_mem_iff` turns `r • B (i, k) ∈ L_t` into `t ≤ i + s(r)`. Forward, `r = u ϖ^n`
  with `u` a unit of `𝔬_E` and `s(r) = e n` (`exists_factorization`). Backward, from
  `r = a ϖ^n` with `a ≠ 0` integral, `s(r) = s(a) + e n ≥ e n` (`shift_mul`, `shift_zpow`,
  `shift_nonneg_of_integer`).
