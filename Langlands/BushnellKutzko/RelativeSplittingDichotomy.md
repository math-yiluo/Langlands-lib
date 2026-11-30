# A dichotomy for two lattice chains normalized by one field

The module `Langlands.BushnellKutzko.RelativeSplittingDichotomy` (namespace
`Langlands.BushnellKutzko.RelativeSplitting`) proves the group-theoretic step in the proof of
Proposition (5.5.5) of Bushnell–Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), `bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`, printed pp. 182–183 (PDF
page = printed page + 12).

Let `F` be a nonarchimedean local field, `E/F` a finite field extension acting on `V`, and
`𝓛`, `𝓛'` two `𝔬_F`-lattice chains normalized by `E^×`. Write `𝓒 = 𝓛.subfieldChain E hL`, of
period `e`, `U = 𝓒.unitFiltration 0` for the `E`-linear units of the order of `𝓛`, `k_E` for
the residue field of `𝔬_E`, and let `φ : U → GL_f(k_E)^e` be a layer reduction in bases `b i`
of the layers `L_i / L_{i+1}` (`IsLayerReduction 𝓒 U _ b φ`). `ν'` is the index in `𝓛'`.

## Results

- `exists_cut`: an antitone function `ν : Fin f → ℤ` that is not constant has a cut
  `0 < r < f` with `ν c < ν a` whenever `a < r ≤ c`. Take `r` least with `ν r < ν 0`.
- `exists_unipotent` (**unipotent elements across a cut**): let `w` be an adapted splitting
  basis of `𝓛` that also splits `𝓛'`, and suppose `ν'(w (c, i)) < ν'(w (a, i))` whenever
  `a < r ≤ c`. Then for every matrix `Z` over `k_E` there is `u ∈ U` with
  - `u - 1 ∈ 𝓛'.endFiltration 1`, and
  - `φ(u) = Pi.mulSingle i (transition i · cornerU r Z · (transition i)⁻¹)`.

  Here `LevelZero.cornerU r Z = 1 + corner(Z)` is the element of the unipotent radical of the
  standard parabolic of type `(r, f - r)` with upper right corner taken from `Z`.
  Proof: lift the corner entries of `Z` to a matrix `N` over `𝔬_E` supported on `a < r ≤ c`.
  Then `N² = 0`, `1 + N ∈ GL_f(𝔬_E)`, and `u` is the block-diagonal unit with block `1 + N`
  at `i` and `1` elsewhere. `u - 1` is `blockEnd` of the family with block `N` at `i`, and
  the hypothesis on `ν'` is the entry condition of `blockEnd_mem_endFiltration` for step `1`.
  The reduction is computed by `layerReduction_blockUnit`.
- `exists_layerReduction_eq` (**block-diagonal units with prescribed reduction**): let `w` be
  an adapted splitting basis of `𝓛` that also splits `𝓛'`, with `ν'(w (a, i))` independent of
  `a`. Then every `m ∈ GL_f(k_E)^e` is `φ(u)` for some `u ∈ U` such that `u` and `u⁻¹` lie
  in `𝓛'.endFiltration 0`. Lift `(transition i)⁻¹ · m i · transition i` to `GL_f(𝔬_E)`
  (`IntegralMatrices.map_residue_surjective`) and take the block-diagonal unit.
- `dichotomy`: with `e` the period of `𝓒`, one of the following holds.
  1. There are `i : Fin e`, `0 < r < f` and `g ∈ GL_f(k_E)` such that for every `Z` some
     `u ∈ U` has `u - 1 ∈ 𝓛'.endFiltration 1` and
     `φ(u) = Pi.mulSingle i (g · cornerU r Z · g⁻¹)`.
  2. There is an `E`-basis `w` indexed by `Fin f × Fin e` splitting `𝓛` and `𝓛'`, with
     `ν(w (a, i)) = i` and `ν'(w (a, i))` independent of `a`.

  Proof: take the basis of `exists_adaptedBasis`. If `ν'` is constant on every block, this
  is case 2. Otherwise `exists_cut` applies to a block, and `exists_unipotent` gives case 1.

In the source, `𝓛' = w 𝓛` for a monomial `w`, case 1 is the situation where a proper
parabolic subgroup of `U(𝔅^i)/U¹(𝔅^i)` appears, and case 2 is the situation where `w`
permutes the block lattices. The dichotomy here is stated for an arbitrary second chain
normalized by `E` and does not use a decomposition `B^× = U(𝔅_m) W̃ U(𝔅_m)`.
