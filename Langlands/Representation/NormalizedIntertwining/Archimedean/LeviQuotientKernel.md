# The kernel of a Levi quotient under transferred numerators

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviQuotientKernel`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field with a Haar measure `μ`), `B` a block shape of `N`
with blocks `π`, and `π̃` blocks of the singleton shape `singletons N` consisting of character
blocks (characters `χ̃_p` of `GL_1(F)`, with `v(g) = χ̃_p(g) v(1)` for every `v` in block `p`).
For a parameter `s ∈ ℂ^{B.length}` write `s̃ = singletonParameter B s` for its refinement
(`s̃_p = s_i` when the coordinate `p` lies in block `i`), and for a permutation `σ` of the blocks
write `σ̃ = singletonPermutation B σ` for the induced permutation of coordinates (module
`TransferCombinatorics`).

Let `Q = leviDistributionTransform B D c ν` be a Levi quotient (`IsLeviQuotient B π π̃ D c ν`,
module `LeviQuotientShift`): a finite sum over index tuples `j` of coefficients times the
integrals over `∏_i K_{B_i}` of the right derivatives along the words `D i (j i)` of skew-hermitian
matrices, against finite measures `ν i (j i)`, which maps `I(π̃, s̃)_K` onto `I(π, s)_K` for every
`s`. Let `Q'` be the same transform for the permuted shape: the data `D`, `c`, `ν` reindexed by
`σ⁻¹`.

## Main statements

- `leviEvaluation B' D' c' ν' hν' π'' u g`: for a Levi product transform with finite measures, the
  linear functional `G ↦ Q'(G)(g)` on `I(π'', u)_K`.
- `leviQuotient_kernel μ B σ hQ χ̃ … χ̃' … P hP hmaj s f hf`. Hypotheses:
  - `χ̃'` describes the permuted blocks `π̃' = permutedBlocks σ̃ π̃` as character blocks;
  - `P` is a meromorphic family of maps `I(π̃, t) → I(π̃', σ̃ t)` and `hP` says it is a presentation
    of `M(σ̃, π̃, ·)` (`IsUnnormalizedPresentation μ σ̃ π̃ P`);
  - `hmaj`: for every length bound `L` there is `c₁` such that, whenever
    `Re(s_i - s_j) > c₁` for all inversions `(i, j)` of `σ`, for every `f ∈ I(π̃, s̃)_K`, every word
    `D'` of at most `L` directions of the compact Levi subalgebra (`compactLeviDirections B`) and
    every `g`, the function `x ↦ G_{D'}(w_σ⁻¹ n(x) g)` is integrable over the inversion radical,
    where `G_{D'} = leviSupMajorant F B D' f` is the supremum over the compact Levi subgroup of the
    iterated right derivative of `f` (module `RightDerivativeCalculus`). This is the conclusion of
    `exists_integrable_leviSupMajorant` (module `LeviMajorantIntegrability`).

  Conclusion: for every `s` and every `f ∈ I(π̃, s̃)_K` with `Q f = 0`, also
  `Q'(num(s̃) f) = 0`.

## Proof

Let `L` bound the lengths of the reordered words `leviWord B (fun i => D i (j i))` over all index
tuples `j`, take `c₁` from `hmaj L` and `c₂` from `hP`, and let `c = max c₁ c₂`.

On the cone `Re(t_i - t_j) > c` (inversions of `σ`): the refined parameter `t̃` lies in the cone
of `hP` (`singletonParameter_cone`), so `den(t̃) ≠ 0` and `value(t̃) f = den(t̃)⁻¹ num(t̃) f` is
the intertwining integral of `f` over the inversion radical of `σ̃`. That integral equals the
integral over the inversion radical of `σ` (`weylRepresentative_singletonPermutation`,
`integral_inversionRadical_singletonPermutation`). Together with the integrability from `hmaj`,
`leviDistributionTransform_intertwining` (module `LeviTransformExchange`) gives
`Q'(value(t̃) f)(g) = ∫ Q f(w_σ⁻¹ n(x) g) dx`, which is `0` when `Q f = 0`. Multiplying by
`den(t̃)` gives `Q'(num(t̃) f) = 0` (`leviDistributionTransform_smul`).

For general `s`, fix `f ∈ I(π̃, s̃)_K` with `Q f = 0` and a point `g`. Move `f` along its flat
section: `shift s̃ t̃ f = h̃_{t̃ - s̃} f`, where `h̃` is the Borel flat weight. Since `Q` commutes with
the flat shifts (`toLinearMap_shift`), `Q(shift s̃ t̃ f) = h_{t - s} · Q f = 0` for every `t`,
with `h` the block flat weight of `B`. Define

`E(t) = h^{σB}_{σ t}(g) · Λ(landing s̃ t̃ f)`,

where `Λ = leviEvaluation … 0 g` and `landing` is from module `LeviLanding`. By `num_shift_coe`,
`permutedParameter_singletonParameter`, `blockFlatWeight_flat` and
`leviDistributionTransform_flat` (module `LeviTransformFlat`; it uses that the words are
skew-hermitian), `E(t) = Q'(num(t̃)(shift s̃ t̃ f))(g)`.

`E` is entire on `ℂ^{B.length}`: the flat weight is `exp(∑_i t_{σ⁻¹ i} L_i(g))`, and
`t ↦ Λ(landing s̃ t̃ f)` is entire by `differentiable_landing` composed with the linear map
`t ↦ t̃`. On the cone, which is open and nonempty (`isOpen_inversionCone`,
`inversionCone_nonempty`), `E` vanishes by the first step applied to `shift s̃ t̃ f`. By the
identity theorem (`Langlands.Analysis.eq_of_differentiable_eqOn_open`), `E = 0`. At `t = s` the
shift is the identity (`FlatWeight.shift_self`), so `Q'(num(s̃) f)(g) = E(s) = 0`.
