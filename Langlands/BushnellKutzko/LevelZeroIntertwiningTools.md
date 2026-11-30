# Tools for the intertwining of an inflated cuspidal representation of `U(𝔅)`

The module `Langlands.BushnellKutzko.LevelZeroIntertwiningTools` (namespace
`Langlands.BushnellKutzko.LevelZeroIntertwining`) collects four independent tools used by
`Langlands.BushnellKutzko.LevelZeroIntertwiningDimension`.

## Representations

- `finrank_intertwiningMap_le_one` (**Schur**): for irreducible complex representations `ρ₁`,
  `ρ₂` of a monoid, with `ρ₁` finite-dimensional, the space of intertwining maps `ρ₁ → ρ₂`
  has dimension at most one. If `T₀ ≠ 0` is an intertwining map it is bijective
  (`Representation.IsIrreducible.bijective_or_eq_zero`). For another `T`, the endomorphism
  `T₀⁻¹ T` has an eigenvalue `c`, so `T - c T₀` is an intertwining map with nonzero kernel,
  hence zero.
- `isIrreducible_tensorPower`: for an irreducible finite-dimensional complex representation
  `σ₀` of a group `H`, the representation `tensorPowerRepresentation σ₀ e` of `H^e` on the
  `e`-fold tensor power is irreducible. This is the Library theorem
  `FiniteTensor.isIrreducible_external`; its hypothesis that self-intertwiners are scalars is
  `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`.

## The translate of a chain

Let `F` be a nonarchimedean local field, `E` a field containing `F` acting on `V`, and `𝓛`
an `𝔬_F`-lattice chain in `V`. For an `E`-linear automorphism `g`:

- `unitEquiv g`: `g` as an `F`-linear equivalence of `V`.
- `translate 𝓛 g`: the chain `g 𝓛` with lattices `g L_i` (`LatticeChain.linearEquivMap`).
- `mem_translate`: `x ∈ (g 𝓛)_i` if and only if `g⁻¹ x ∈ L_i`; `apply_mem_translate`:
  `g v ∈ (g 𝓛)_i` for `v ∈ L_i`.
- `translate_normalized`: if `E^×` normalizes `𝓛`, it normalizes `g 𝓛`, because `g` commutes
  with the scalars of `E`.
- `mem_endFiltration_translate`: an `E`-linear `x` lies in `(g 𝓛).endFiltration s` if and
  only if `g⁻¹ x g` lies in `𝓛.endFiltration s`.

## Layer reductions

For a finite extension `E/F` normalizing `𝓛`, with `𝓒 = 𝓛.subfieldChain E hL`:

- `mem_endFiltration_subfieldChain`: an `E`-linear endomorphism in `𝓛.endFiltration s` lies
  in `𝓒.endFiltration s`.
- `layerReduction_eq_one`: let `φ` be a layer reduction of `U = 𝓒.unitFiltration 0`
  (`IsLayerReduction 𝓒 U _ b φ`). If `u ∈ U` satisfies `u - 1 ∈ 𝓒.endFiltration 1`, then
  `φ(u) = 1`. Indeed `u v - v ∈ L_{i+1}` for `v ∈ L_i`, so the defining property of the layer
  reduction says that the matrix `φ(u)_i` fixes every coordinate vector.

The chain `g 𝓛` and the two conjugation statements serve to express, for the chain `y⁻¹ 𝓛`
or `y 𝓛`, the groups `y⁻¹ U y` and `y U y⁻¹` that occur in the intertwining of
representations of `U`, as in the proof of (5.5.5) of Bushnell–Kutzko, *The admissible dual
of GL(N) via compact open subgroups* (1993), `bushnell-kutzko-1993-admissible-dual-gln`,
SHA-256 `811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`, printed p. 183
(PDF page = printed page + 12).
