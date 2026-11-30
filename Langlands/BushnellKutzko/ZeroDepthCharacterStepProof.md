# Proof of the depth-zero simple-character step of BK93 (8.1.5)

Module: `Langlands.BushnellKutzko.ZeroDepthCharacterStepProof`.

`zeroDepthCharacterStep` proves `ZeroDepthCharacterStepStatement` (module
`SplitTypeExistenceSteps`) at its three independent universes: `uF` for the local field, `uπ`
for the space of `π` and `uρ` for the space of the contained representation `ρ`. Let `F` be a
nonarchimedean local field, `N > 0`, `ψF` an additive character of `F` satisfying
`IsBKAdditiveCharacter` (trivial on the maximal ideal, nontrivial on the valuation ring), and
`π` an irreducible smooth complex representation of `GL_N(F)`; admissibility is not assumed. If
`S = [𝔄, n, 0, β]` is a simple stratum with `S.r = 0` and `π` contains a simple character
`θ ∈ C(𝔄, 0, β)`, then `π` contains (`ContainsType`) a pair `(K, ρ)` that is a simple type
(`IsGLSimpleType`) or whose transport along `toLin` is a split type of level `(x, 0)` for some
`x` (`IsPositiveZeroSplitType`).

This is the case `m = 0` of the proof of Bushnell and Kutzko, *The admissible dual of GL(N) via
compact open subgroups*, Annals of Mathematics Studies 129 (1993), (8.1.5), printed
pp. 268–270 (PDF pp. 280–282), including Lemma (8.1.6). The registered source is
`bushnell-kutzko-1993-admissible-dual-gln` (SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`).

## The proof

The theorem is the term

```
zeroDepthCharacterStepReduction.{uF, uπ, uρ} betaExtension.{uF, uF, 0, 0, 0}
  zeroDepthNonCuspidalStep.{uF, uπ}
```

with three ingredients:

- `zeroDepthCharacterStepReduction` (module `ZeroDepthCharacterStepReduction`) proves
  `ZeroDepthCharacterStepReductionStatement`: `BetaExtensionStatement` at the universe levels
  `uF, uF, 0, 0, 0` and `ZeroDepthNonCuspidalStepStatement` at `uF, uπ` together imply
  `ZeroDepthCharacterStepStatement` at `uF, uπ, uρ`. In `exists_beta_tensor_intertwining`, the
  reduction applies the existence clause with `V = Fin N → F` and with `η` on `Fin dη → ℂ`. The
  clause supplies a `β`-extension `κ` on `Fin dκ → ℂ`. The classification clause is not used.
- `betaExtension` (module `BetaExtensionProof`) proves `BetaExtensionStatement` at all five of
  its universe levels: the existence and classification of `β`-extensions, BK93 (5.2.2)(i)–(ii).
  It is used at `uF, uF, 0, 0, 0`.
- `zeroDepthNonCuspidalStep` (module `ZeroDepthNonCuspidalStepProof`) proves
  `ZeroDepthNonCuspidalStepStatement` at `uF, uπ`: if a smooth representation `π` of `GL_N(F)`
  admits a nonzero `J(β, 𝔄)`-intertwining map from `κ ⊗ ξ`, where `κ` is a `β`-extension and the
  restriction of `ξ` to `U(𝔅)` is inflated from an external tensor product of irreducible
  representations of the `GL(m_i, k_E)` with a noncuspidal factor, then `π` contains a simple
  character of a stratum `T` with `T.r = 0` whose lattice chain has strictly larger period than
  that of `S`. This is BK93 p. 269 with Lemma (8.1.6).

## The route of the reduction

The page of `ZeroDepthCharacterStepReduction` describes the argument in detail. BK93 take the
hereditary order `𝔄` minimal; the reduction replaces this by strong induction on `N` minus the
period `e(𝔄)` of the lattice chain of `S`. In each step, `zeroDepth_step` uses
`BetaExtensionStatement` (through `exists_beta_tensor_intertwining`) to find a Heisenberg
representation `η` over `θ`, a `β`-extension `κ` of `η`, an irreducible representation `ξ` of
`J(β, 𝔄)` trivial on `J¹(β, 𝔄)`, and a nonzero `J(β, 𝔄)`-map from `κ ⊗ ξ` to `π`. Through the
surjective layer reduction of `U(𝔅)` onto `∏_i GL(m_i, k_E)`, the representation `ξ` is
equivalent to the inflation of an external tensor product of irreducible classes `a_i`. Then:

1. If some `a_i` is not cuspidal, `ZeroDepthNonCuspidalStepStatement` gives a stratum `T` with
   `T.r = 0`, `ContainsSimpleCharacter ψF π T` and `e(𝔄_S) < e(𝔄_T) ≤ N`, and the induction
   hypothesis applies to `T`.
2. Otherwise `π` contains the transport of `(J(β, 𝔄), κ ⊗ ξ)` to a pair of `GL_N(F)`. If two of
   the cuspidal classes of the layers differ, this pair is a split type of level `(n / e(𝔄), 0)`
   (`IsPositiveZeroSplitType`). If they are all equal, it is a simple type (`IsGLSimpleType`,
   through data of kind (a) of `IsSimpleTypeData`).

The hypotheses `0 < N` and `π.IsIrreducible` of `ZeroDepthCharacterStepStatement` are not used.
