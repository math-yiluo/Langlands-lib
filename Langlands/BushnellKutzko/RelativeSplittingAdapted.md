# Adapted splitting bases of two chains normalized by one field

The module `Langlands.BushnellKutzko.RelativeSplittingAdapted` (namespace
`Langlands.BushnellKutzko.RelativeSplitting`) builds on
`Langlands.BushnellKutzko.RelativeSplittingLayers`. Let `F` be a nonarchimedean local field,
`E/F` a finite field extension acting on `V`, and `𝓛`, `𝓛'` two `𝔬_F`-lattice chains in `V`
normalized by `E^×`. Write `𝓒 = 𝓛.subfieldChain E hL`, of period `e` over
`𝔬_E = subfieldIntegers F E`, with residue field `k_E`, and `ν`, `ν'` for the indices of
vectors in `𝓛`, `𝓛'`.

Source: Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12). In the source, an `𝔬_F`-basis of a lattice chain, (1.1.7), printed p. 23, is a basis
whose `𝔬_F`-span is one lattice `L_i` of the chain. Every lattice of the chain is then the
direct sum of the groups `𝔭_F^{a(j,k)} v_k`. By (1.1.9), printed pp. 23–24, two chains have a
common basis in this sense if and only if their intersection and their union are lattice
chains. The splitting property `Splits` used here is coordinatewise: a lattice that contains
a combination contains each of its terms. It is weaker than the source's notion. Over `F`,
the period-one chains through `𝔬_F²` and through `𝔬_F e₁ ⊕ 𝔭_F e₂` are both split by the
standard basis. They have no lattice in common, so by (1.1.9) they have no common basis in the
sense of (1.1.7). Every pair of chains normalized by `E` has a common splitting basis in the
coordinatewise sense, with no further condition. This is the Library theorem
`PureApproximation.exists_relSplits_basis_both`, and the results below start from it. The
block arrangement of a principal order in a basis adapted to its chain is (5.5.1)–(5.5.3),
printed p. 181, and the double coset decomposition it leads to is (5.5.4), printed p. 182.

## Existence

- `exists_normalized_basis`: there are `n` and an `E`-basis `w : Fin n → V` splitting both
  chains with `0 ≤ ν(w j) < e` for all `j`. Start from a common relative splitting basis and
  multiply `w j` by `ϖ^{-⌊ν(w j)/e⌋}` for a uniformizer `ϖ` of `E`; this adds a multiple of
  `e` to the index (`index_smul`, `shift_zpow`) and keeps both splitting properties
  (`Splits.smul`).
- `exists_adaptedBasis` (**adapted common splitting basis**): let `e` be the period of `𝓒` and
  suppose the layers `L_i / L_{i+1}`, `0 ≤ i < e`, have bases indexed by `Fin f`. Then there
  is an `E`-basis `w` of `V` indexed by `Fin f × Fin e` with
  - `Splits E 𝓛 w` and `Splits E 𝓛' w`;
  - `ν(w (a, i)) = i` for all `a, i`;
  - `a ↦ ν'(w (a, i))` antitone for every `i`.

  Proof: take the basis of `exists_normalized_basis`. Its vectors of index `i` give a basis
  of `L_i / L_{i+1}` (`layerBasis`), so there are exactly `f` of them. Number them by
  `Fin f` so that `ν'` is antitone (`Tuple.sort`), and reindex the basis along the resulting
  bijection `Fin f × Fin e ≃ Fin n`.

## Layers in an adapted basis

Let `w` be an `E`-basis indexed by `Fin f × Fin e` with `Splits E 𝓛 w`, `e` the period of `𝓒`,
and `ν(w (a, i)) = i`.

- `adapted_sep`: an index `ν(w j)` congruent to `i` modulo `e` equals `i`.
- `adaptedLayerBasis … i`: the `k_E`-basis of `L_i / L_{i+1}` formed by the classes of the
  vectors `w (a, i)`, `a : Fin f` (`adaptedLayerBasis_apply`).
- `transitionMatrix … b i`, `transitionInv … b i`, `transition … b i`: for given bases
  `b i` of the layers, the matrix of the classes of the `w (a, i)` in the basis `b i`, its
  inverse, and the resulting element of `GL_f(k_E)`.
- `layerReduction_mul_transition` (**layer reduction in an adapted basis**): let `φ` be a
  layer reduction of the group `U` of `E`-linear units of the order of `𝓛`
  (`IsLayerReduction 𝓒 (𝓒.unitFiltration 0) _ b φ`), `u ∈ U` with matrix `X` in the basis
  `w`, and suppose the diagonal block `i` of `X` is a matrix `Y` over `𝔬_E`:
  `X (a, i) (c, i) = Y a c`. Then

  `φ(u)_i · transition i = transition i · Ȳ`,

  where `Ȳ` is the residue of `Y`.
  Proof: `u (w (c, i)) = ∑_j X j (c, i) • w j`. Every term lies in `L_i` by splitting. The
  terms with `j` outside the block `i` lie in `L_{i+1}` (`smul_mem_succ`). So the class of
  `u (w (c, i))` is `∑_a Ȳ a c` times the class of `w (a, i)`. The defining property of the
  layer reduction expresses the coordinates of this class in the basis `b i` as `φ(u)_i`
  applied to the coordinates of the class of `w (c, i)`, which is the column `c` of
  `transition i`.
