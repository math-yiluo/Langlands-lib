# Proof of the noncuspidal depth-zero simple-character step

Module: `Langlands.BushnellKutzko.ZeroDepthNonCuspidalStepProof`.

`zeroDepthNonCuspidalStep` proves `ZeroDepthNonCuspidalStepStatement` at its own universes `uF`
(the local field) and `uπ` (the space of `π`). This is the noncuspidal case of the depth-zero
step in the proof of Bushnell and Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), (8.1.5), printed p. 269 to the top of p. 270 (PDF pp. 281–282), including
Lemma (8.1.6). The registered source is `bushnell-kutzko-1993-admissible-dual-gln` (SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`).

## The proof

The theorem is `zeroDepthNonCuspidalStepReduction nestedBetaExtensionInduction`:

- `zeroDepthNonCuspidalStepReduction` (module `ZeroDepthNonCuspidalStepReduction`) proves
  `ZeroDepthNonCuspidalStepReductionStatement`, the implication from
  `NestedBetaExtensionInductionStatement`, at the universe levels `uF, uF, 0, 0, 0`, to
  `ZeroDepthNonCuspidalStepStatement`. At these levels the vector space is `Fin n → F` and the
  representations of the compact open subgroups act on spaces `Fin d → ℂ`.
- `nestedBetaExtensionInduction` (module `NestedBetaExtensionInductionProof`) proves
  `NestedBetaExtensionInductionStatement` at all universe levels. This is the nested-order form
  of the existence part of BK93 (5.2.5), with the equivalence of the representations of
  `U(𝔅') U¹(𝔄')` coinduced from `κ | U(𝔅') J¹(β, 𝔄)` and from `κ'`.

## The route

The page of `ZeroDepthNonCuspidalStepReduction` describes the argument in steps. In outline:

1. Since some `σ_i` is not cuspidal, a proper parabolic subgroup of `GL(m_i, k_E)` has a
   unipotent radical on which `σ_i` has a nonzero fixed vector.
2. `exists_zeroDepth_parabolicRefinement` (module `ZeroDepthParabolicRefinement`) refines the
   lattice chain of `S` at the layer `i` to the chain of a simple stratum `T = [𝔄', n', 0, β]`
   of strictly larger period. Every element of `U¹(𝔅')` has layer reduction in that unipotent
   radical at the layer `i` and the identity at the other layers.
3. The Library's transfer of simple characters gives `θ' ∈ C(𝔄', 0, β)` corresponding to `θ`.
   Its Heisenberg representation `η'` and the nested-order transport give `κ'` and the
   equivalence of the representations of `U(𝔅') U¹(𝔄')` coinduced from
   `κ | U(𝔅') J¹(β, 𝔄)` and from `κ'`.
4. The fixed vector of step 1, together with nonzero vectors of the other `σ_j`, gives a nonzero
   vector `w` of `ξ` fixed by `U¹(𝔅')`. The layer reduction is surjective
   (`LatticeChain.layerReduction_surjective`), so every `ξ`-stable subspace is `0` or
   everything. Hence the map `u ↦ f (u ⊗ w)`, for the given intertwining map `f` from `κ ⊗ ξ`
   to `π`, is nonzero, and it intertwines `κ` and `π` on `U(𝔅') J¹(β, 𝔄) ∩ U¹(𝔄')`.
5. An eigenvector lemma for coinduced representations (module
   `Langlands.Representation.Clifford.CoinductionEigenvector`), applied to this map and the
   equivalence of step 3, gives a nonzero vector of `π` on which `H¹(β, 𝔄')` acts by `θ'`. This
   replaces the Mackey argument of Lemma (8.1.6). So `π` contains `θ'`, which gives
   `ContainsSimpleCharacter ψF π T`.
