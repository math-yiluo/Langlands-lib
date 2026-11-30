# Normal form of the automorphisms intertwining an inflated cuspidal representation of `U(𝔅)`

The module `Langlands.BushnellKutzko.LevelZeroIntertwiningNormalForm` (namespace
`Langlands.BushnellKutzko.LevelZeroIntertwining`) proves the normal form of intertwining
elements for the group of `E`-linear units of a hereditary order.

Let `F` be a nonarchimedean local field, `E/F` a finite field extension acting on `V`, and
`𝓛` an `𝔬_F`-lattice chain in `V` normalized by `E^×`. Write `𝓒 = 𝓛.subfieldChain E hL`, of
period `e`, `U = 𝓒.unitFiltration 0`, `k_E` for the residue field of
`𝔬_E = subfieldIntegers F E`, `b i` for bases indexed by `Fin f` of the layers
`L_i / L_{i+1}`, `0 ≤ i < e`, and `φ : U → GL_f(k_E)^e` for a layer reduction
(`IsLayerReduction 𝓒 U _ b φ`). Let `σ₀` be a cuspidal representation of `GL_f(k_E)`
(irreducibility is not assumed) and `Σ = (tensorPowerRepresentation σ₀ e).comp φ`. The index of
a nonzero vector `x` in a chain is the largest `t` with `x` in the `t`-th lattice
(`LatticeChain.index`); `y⁻¹ 𝓛` is the chain of lattices `y⁻¹ L_t` (`translate 𝓛 y⁻¹`).

Source: Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12): the decomposition `B^× = U(𝔅_m) W̃ U(𝔅_m)` of (5.5.4), printed p. 182, Proposition
(5.5.5), printed pp. 182–183, and the groups `W₀(𝔅)`, `D(𝔅)` of (5.5.8)–(5.5.9), printed
pp. 183–184. The source first writes `y = u w u'` with `w` monomial and then shows that an
intertwining `w` normalizes `𝔐(𝔅)^×`. The proof here goes through a common splitting basis of
`𝓛` and `y⁻¹ 𝓛` and gets the block form directly.

## Results

- `index_translate_inv`: the index of a nonzero `x` in the chain `y⁻¹ 𝓛` is the index of
  `y x` in `𝓛`.
- `exists_constant_basis_of_intertwines` (**cuspidal elimination**): if `y` intertwines `Σ`,
  there is an `E`-basis `w` indexed by `Fin f × Fin e` splitting `𝓛` and `y⁻¹ 𝓛`, with
  `w (a, i)` of index `i` in `𝓛` and with index in `y⁻¹ 𝓛` independent of `a`.
  Proof: apply `RelativeSplitting.dichotomy` to `𝓛` and `y⁻¹ 𝓛`. Its first case gives a
  factor `i`, an element `g` and elements `u_Z ∈ U`, one for each `f × f` matrix `Z` over
  `k_E`, such that `y u_Z y⁻¹` lies in the first unit subgroup
  (`LevelZeroIntertwining.conj_mem_unitFiltration_one`) and `φ(u_Z)` is
  `g (1 + corner(Z)) g⁻¹` in the factor `i` and `1` elsewhere. Since `y u_Z y⁻¹` has trivial
  reduction (`LevelZeroIntertwining.layerReduction_eq_one`), every intertwiner `T` at `y`
  satisfies `T = Σ(u_Z) ∘ T`. The sum over `Z` of the `Σ(u_Z)` is zero by cuspidality
  (`LevelZero.sum_tensorPower_cornerU_eq_zero`), so `T` multiplied by the number of matrices
  `Z` is zero, and `T = 0`, against the hypothesis. So the second case holds.
- `exists_normalForm` (**normal form**): let `v i k ∈ L_i` have class `b i k`, let `ϖ` be an
  irreducible element of `𝔬_E`, and let `y` intertwine `Σ`. Then there are a permutation `τ`
  of `Fin e`, integers `a i`, and `E`-linear automorphisms `m`, `g`, `g'` with `g, g' ∈ U`,
  `y = g m g'`, and

  `m (v i k) = ϖ ^ (a i) • v (τ i) k` for all `i, k`.

  Proof: let `w₁` be the basis of `exists_constant_basis_of_intertwines`. The vectors
  `y (w₁ (c, i))` form a basis splitting `𝓛`, and their index `ψ(i)` depends only on `i`.
  Write `ψ(i) = τ₀(i) + e · a_i` with `0 ≤ τ₀(i) < e`. The vectors
  `w₃ (c, i) = ϖ^{-a_i} • y (w₁ (c, i))` form a splitting basis with `w₃ (c, i)` of index
  `τ₀(i)`. Those of index `j` give a basis of `L_j / L_{j+1}`
  (`RelativeSplitting.layerBasis`), which has dimension `f`, and `f > 0` because the layers
  are nonzero (`LatticeChain.layer_nontrivial`); so `τ₀` is surjective, hence a permutation
  `τ`. Reindexing, `w₄ (c, τ i) = w₃ (c, i)` is an adapted splitting basis of `𝓛`. By
  `RelativeSplitting.exists_unit_of_lifts` there are `g₁, g₄ ∈ U` with
  `g₁ (w₁ (c, i)) = v i c` and `g₄ (w₄ (c, j)) = v j c`. Put `m = g₄ y g₁⁻¹`. Then
  `m (v i k) = g₄ (y (w₁ (k, i))) = ϖ^{a_i} • g₄ (w₄ (k, τ i)) = ϖ^{a_i} • v (τ i) k`, and
  `y = g₄⁻¹ m g₁`.
