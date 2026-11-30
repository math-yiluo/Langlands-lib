# Normal form of the elements of `B_β^×` intertwining an inflated cuspidal representation of `U(𝔅_β)`

The module `Langlands.BushnellKutzko.CentralizerIntertwiningNormalForm` defines one
proposition and proves nothing:

```lean
def Langlands.BushnellKutzko.CentralizerIntertwiningNormalFormStatement : Prop
```

The module `Langlands.BushnellKutzko.CentralizerIntertwiningNormalFormProof` proves it
(`centralizerIntertwiningNormalForm`). The module
`Langlands.BushnellKutzko.SimpleTypeFactorization` uses it for the factorization of the
intertwining double cosets of a simple type.

## Statement

Let `S` be a simple stratum over a nonarchimedean local field `F`, `E = F[β]`
(`elementAlgebra S.b`), `𝓛_E = S.chain.subfieldChain E _` the `𝔬_E`-lattice chain of `𝔅_β`,
of period `e`, `k_E` the residue field of `𝔬_E = subfieldIntegers F E`, and
`U = U(𝔅_β) = relativeUnitFiltration S.chain S.b 0`. Let

- `σ₀` be a cuspidal representation of `GL_f(k_E)` on `Fin d → ℂ` (irreducibility is not
  assumed),
- `b i` be a `k_E`-basis of the layer `L_i / L_{i+1}` for `0 ≤ i < e`, and
  `φ : U → GL_f(k_E)^e` a homomorphism with `IsLayerReduction 𝓛_E U _ b φ`,
- `v i k ∈ L_i` be vectors with class `b i k` in `L_i / L_{i+1}`,
- `π` be an irreducible element of `𝔬_E`.

Then for every `y ∈ B_β^× = centralizerUnitGroup S.b` in
`representationSelfIntertwining ((tensorPowerRepresentation σ₀ e).comp φ)` there are a
permutation `τ` of `Fin e`, exponents `a : Fin e → ℤ` and `w ∈ B_β^×` with

`w (v i k) = π ^ (a i) • v (τ i) k` for all `i, k`, and `y ∈ U w U`.

## Mathematical context

The vectors `v i k` form an `E`-basis of `V`, and `L_t` is the `𝔬_E`-span of the `π^c v i k`
with `i + e c ≥ t` (`exists_basis_of_lifts` and `mem_lattice_iff_repr` in the module
`Langlands.BushnellKutzko.RelativeSplittingLifts`). So `w` is determined by `(τ, a)`. These
`w` are the elements of `W̃(𝔅) = W₀(𝔅) ⋉ D(𝔅)` of BK93 (5.5.8)–(5.5.9) for the basis `v`.

The statement combines two results of BK93 (5.5). The first is (5.5.4): fix the `E`-basis
`𝒱` of `V` adapted to the `𝔬_E`-lattice chain of the minimal order `𝔅_m` chosen in (5.5.1)
(the source calls it an `𝔬_E`-basis of that lattice chain), let `D` be the group
of elements of `B^×` that are diagonal relative to `𝒱` with all eigenvalues powers of `π_E`,
let `W₀` be the group of permutations of `𝒱`, and put `W̃ = D ⋊ W₀`; then
`B^× = U(𝔅_m) W̃ U(𝔅_m)`, hence also `B^× = U(𝔅) W̃ U(𝔅)`. The second is Proposition
(5.5.5): an element of `W̃` that intertwines `σ | U(𝔅)` normalizes `𝔐(𝔅)^×`. Every element
of `W̃(𝔅)` normalizes `𝔐(𝔅)^×`. On printed p. 184 the source says that `W̃(𝔅)` is precisely
the `W̃`-normalizer of `𝔐(𝔅)^×`. That is not literally true: in a block of size at least
two, the transposition of two basis vectors lies in `W̃` and in `𝔐(𝔅)^×`, so it normalizes
`𝔐(𝔅)^×`, but it is not in `W̃(𝔅)`. What holds is that every normalizing `w ∈ W̃` factors as
`w = v m` with `v ∈ W̃(𝔅)` and `m ∈ 𝔐(𝔅)^×` a permutation of the basis vectors inside each
block (the page of `PositiveDepthTypeIntertwiningDimensionStatement` gives the argument).
Since `m ∈ 𝔐(𝔅)^× ⊆ U(𝔅)`, the double cosets `U(𝔅) w U(𝔅)` and `U(𝔅) v U(𝔅)` agree.
Together these give the statement of (5.5.11) at the level of `U(𝔅)`: every element of
`B_β^×` intertwining the inflation of `σ₀ ⊗ ⋯ ⊗ σ₀` lies in `U(𝔅) W̃(𝔅) U(𝔅)`. In the
statement above the elements of `W̃(𝔅)` are taken relative to the basis `v` instead of `𝒱`.

## Source

Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12): (5.5.1), printed p. 181; (5.5.4)–(5.5.5), printed pp. 182–183; (5.5.8)–(5.5.9),
printed pp. 183–184; (5.5.11), printed p. 185.
