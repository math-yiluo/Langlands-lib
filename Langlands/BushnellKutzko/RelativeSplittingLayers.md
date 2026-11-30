# The layers of a lattice chain in a relative splitting basis

The module `Langlands.BushnellKutzko.RelativeSplittingLayers` (namespace
`Langlands.BushnellKutzko.RelativeSplitting`) continues
`Langlands.BushnellKutzko.RelativeSplittingCoordinates`. Let `F` be a nonarchimedean local
field, `E/F` a finite field extension acting on the `F`-vector space `V`, and `𝓛 = (L_t)` an
`𝔬_F`-lattice chain normalized by `E^×`. Write `𝓒 = 𝓛.subfieldChain E hL` for the same
lattices as a chain over `𝔬_E = subfieldIntegers F E`, of period `e`, and `k_E` for the
residue field of `𝔬_E`. The layer `𝓒.Layer t = L_t / L_{t+1}` is a `k_E`-vector space. Let
`w` be an `E`-basis of `V`, indexed by a finite type, with `Splits E 𝓛 w`, and let
`ν(w j) = 𝓛.index hπ (w j)`.

The result is the residue-field form of the lattice description in a splitting basis,
Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`, (1.1.7), printed p. 23,
and (5.5.2), printed p. 181 (PDF page = printed page + 12). The source's bases in (1.1.7)
span a lattice of the chain. The splitting bases here need not, but they give the same
decomposition: since `w` splits `𝓛`, each `L_t` is the direct sum of its intersections with
the lines `E • w j`.

## Results

- `residue_smul_intervalMk`: for `x ∈ 𝔬_E` and `v ∈ L_t`, the residue of `x` times the class
  of `v` in `L_t / L_{t+1}` is the class of `x • v`.
- `sum_intervalMk`: the class of a finite sum of vectors of `L_t` is the sum of the classes.
- `layerVec 𝓛 hL hπ w t j`: the class in `L_t / L_{t+1}` of a basis vector `w j` of index
  `t`. The index type is `{j // ν(w j) = t}`.
- `smul_mem_succ`: if `a • w j ∈ L_t`, `ν(w j) ≠ t`, and `ν(w j) ≡ t (mod e)` would force
  `ν(w j) = t`, then `a • w j ∈ L_{t+1}`. Indeed `ν(a • w j) = ν(w j) + n e` for an integer
  `n` (`exists_factorization`), and this is at least `t` and different from `t`.
- `linearIndependent_layerVec`: the classes `layerVec … t j` are linearly independent over
  `k_E`. Given a vanishing combination, lift the coefficients to `x j ∈ 𝔬_E`. Then
  `∑ x j • w j ∈ L_{t+1}`, so each `x j • w j ∈ L_{t+1}` by splitting, hence `s(x j) ≥ 1`
  when `x j ≠ 0`, and `x j` is not a unit (`not_isUnit_of_shift_pos`). So every residue is
  zero.
- `span_layerVec`: suppose no basis vector other than those of index `t` has index congruent
  to `t` modulo `e` (hypothesis `hsep`). Then the classes `layerVec … t j` span the layer.
  For `v ∈ L_t`, each term `r j • w j` of `v` lies in `L_t`. If `ν(w j) = t`, then
  `s(r j) ≥ 0` and `r j ∈ 𝔬_E` (`exists_integer_of_shift_nonneg`). The other terms lie in
  `L_{t+1}` by `smul_mem_succ`. So the class of `v` is the combination of the classes
  `layerVec … t j` with the residues of the `r j`.
- `layerBasis 𝓛 hL hπ hw t hsep`: the resulting `k_E`-basis of `L_t / L_{t+1}`, indexed by
  `{j // ν(w j) = t}`, with `layerBasis_apply`.
