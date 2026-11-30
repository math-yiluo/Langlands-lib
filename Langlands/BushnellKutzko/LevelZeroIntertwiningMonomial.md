# Monomial automorphisms intertwine the inflated tensor power

The module `Langlands.BushnellKutzko.LevelZeroIntertwiningMonomial` (namespace
`Langlands.BushnellKutzko.LevelZeroIntertwining`) proves the converse of the normal form of
`Langlands.BushnellKutzko.LevelZeroIntertwiningNormalForm`.

Let `F` be a nonarchimedean local field, `E/F` a finite field extension acting on `V`, and
`𝓛` an `𝔬_F`-lattice chain in `V` normalized by `E^×`. Write `𝓒 = 𝓛.subfieldChain E hL`, of
period `e`, `U = 𝓒.unitFiltration 0`, `k_E` for the residue field of
`𝔬_E = subfieldIntegers F E`, `b i` for bases indexed by `Fin f` of the layers
`L_i / L_{i+1}`, `0 ≤ i < e`, and `φ : U → GL_f(k_E)^e` for a layer reduction
(`IsLayerReduction 𝓒 U _ b φ`). The index of a nonzero vector `x` is the largest `t` with
`x ∈ L_t` (`LatticeChain.index`).

Source: Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12). The vectors `v i k` of `intertwines_of_monomial` below form an `E`-basis of `V`
(`RelativeSplitting.exists_basis_of_lifts`), and its elements `m` are the elements of
`W̃(𝔅) = W₀(𝔅) ⋉ D(𝔅)` of (5.5.8)–(5.5.9), printed pp. 183–184, written relative to that
basis instead of the basis of (5.5.1): `D(𝔅)` consists of the block scalars `ϖ^{a_i}` and
`W₀(𝔅)` of the block permutations. In the proof of
Lemma (5.6.7), printed p. 190, BK93 observe that `Π(𝔅)` intertwines `σ | U(𝔅)` because it
permutes the equivalent tensor factors of `σ`; the theorem `intertwines_of_monomial` is this
observation for every such `m`. Combined with (5.2.7) and (5.3.2), as in the proof of
(5.6.7), it gives the converse of Proposition (5.5.11) stated in the remark after it, printed
p. 185: every element of `J W̃(𝔅) J` intertwines the simple type (BK93 subsume this in the
proof of (5.6.6)).

## Results

For an `E`-basis `B` of `V` indexed by `Fin e × Fin f` that splits `𝓛`, with `B (i, k)` of
index `i`:

- `exists_integral_block`: for `u ∈ U` and `i`, the diagonal block `i` of the matrix of `u`
  in `B` has entries in `𝔬_E`: there is `Y` over `𝔬_E` with
  `B.repr (u (B (i, l))) (i, k) = Y k l`.
- `layerReduction_eq_residue`: if moreover the class of `B (i, k)` in `L_i / L_{i+1}` is
  `b i k` for all `i, k`, then for `u ∈ U`, an index `i` and any matrix `Y` over `𝔬_E` with
  `B.repr (u (B (i, l))) (i, k) = Y k l` for all `k, l`, the matrix of `φ(u)_i` is the residue
  of `Y`. This is
  `RelativeSplitting.layerReduction_mul_transition`, where the change of basis `transition i`
  is the identity because the basis lifts `b`.

For a group `H` and a representation `σ₀` of `H`:

- `reindex_comp_tensorPower`: let `τ` be a permutation of `Fin e` and `P` the permutation of
  the tensor factors `PiTensorProduct.reindex ℂ _ τ.symm`, `P(⊗ x_i) = ⊗ x_{τ i}`. If
  `g' (τ i) = g i` for all `i`, then
  `P ∘ tensorPowerRepresentation σ₀ e g' = tensorPowerRepresentation σ₀ e g ∘ P`.

- `intertwines_of_monomial` (**monomial automorphisms intertwine**): let `v i k ∈ L_i` have
  class `b i k`, let `ϖ` be an irreducible element of `𝔬_E`, `τ` a permutation of `Fin e`,
  `a i` integers, and `m` an `E`-linear automorphism with
  `m (v i k) = ϖ ^ (a i) • v (τ i) k`. Then `m` intertwines
  `(tensorPowerRepresentation σ₀ e).comp φ` for every representation `σ₀` of `GL_f(k_E)` on
  a nonzero space.
  Proof: the `v i k` form a splitting basis `B` (`RelativeSplitting.exists_basis_of_lifts`).
  The coordinates satisfy `B.repr (m x) (τ i, k) = ϖ^{a_i} · B.repr x (i, k)`, and
  `m⁻¹ (B (τ i, l)) = ϖ^{-a_i} • B (i, l)`. Hence, for any `h`, the block `τ i` of `m h m⁻¹`
  equals the block `i` of `h`. For `h ∈ U ∩ m⁻¹ U m`, `layerReduction_eq_residue` gives
  `φ(m h m⁻¹) (τ i) = φ(h) i`. Write `Σ = (tensorPowerRepresentation σ₀ e).comp φ`. By
  `reindex_comp_tensorPower`, the permutation `P` of the tensor factors satisfies
  `P ∘ Σ(m h m⁻¹) = Σ(h) ∘ P` for these `h`, so `P` lies in the intertwining space of `m`,
  and `P ≠ 0` because the tensor power of a nonzero space is nonzero.
