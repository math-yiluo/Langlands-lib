# Forms induced from a discrete automorphic representation of a standard Levi subgroup

Module `Langlands.Global.SplitBCInducedSlice`, namespace `Langlands.Global.ClassicalMatrixModel`.

## Mathematical content

Let `K` be a number field, `G = splitBC K b n` the split group `Sp_{2n}` (`b = .sp`) or
`SO_{2n+1}` (`b = .oddSO`) over `K`, `c` cuts of `n` with widths `n_k`, and
`M = standardLevi K b n c ≅ GL_{n_1} × ⋯ × GL_{n_r} × G_-`, `G_- = splitBC K b (n - c.last)`,
the standard Levi subgroup, with the product decomposition `ι = adelicLeviHom K b c` of the
module `Langlands.Global.SplitBCLeviBlocks`. Let `P ∈ 𝒫(M)` be the block parabolic
`chamberParabolic K b n e` of a chamber weight `e` (`he : IsChamberWeight K b n c e`, module
`Langlands.Global.SplitBCSameLeviIntertwining`), with unipotent radical `N_P`.

In the proof of Proposition 2.3.1 of Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups* (§2.3, pp. 83–86), the global intertwining operators act on
the space of the induced representation `I_P(π̇)` of the automorphic representation

`π̇ = Π̇_1 ⊗ ⋯ ⊗ Π̇_r ⊗ π̇_-`

of `M(𝔸_K)`, with cuspidal automorphic representations `Π̇_k` of the `GL_{n_k}` and a discrete
automorphic representation `π̇_-` of `G_-`. A vector of `I_P(π̇)` is a function `φ` on `G(𝔸_K)`
that is left invariant under `N_P(𝔸_K)` and whose restrictions
`m ↦ δ_P(m)^{-1/2} φ(m x)` to `M(𝔸_K)`, for `x ∈ G(𝔸_K)`, lie in the space of `π̇`. Vectors of
the algebraic tensor product `Π̇_1 ⊗ ⋯ ⊗ Π̇_r ⊗ π̇_-`, realized as functions on
`M(𝔸_K) = ∏_k GL_{n_k}(𝔸_K) × G_-(𝔸_K)`, are the finite sums of products
`∏_k f_k(g_k) · f_-(h)` of automorphic forms in the factors. This motivates a
pointwise test with continuous representatives of `L²` classes. Its interpretation
in the inducing representation uses the hypotheses described below.

## Definitions

- `locallyOfFiniteType_chamberParabolic K b n e` (instance): the block parabolic of weights `e` is
  locally of finite type over `K`, being a closed subscheme of `splitBC K b n` through
  `chamberParabolicHom K b n e`. It is needed for the character powers `parameterPower` on its
  adelic points.
- `chamberLeviPoint he : (∏_k GL_{n_k}(𝔸_K)) × G_-(𝔸_K) →* P(𝔸_K)`: `adelicLeviHom K b c`
  followed by the inclusion `chamberLeviHom he : M ⟶ P` on adelic points.
- `IsInducedFromSlices he TGL iGL PiGL Tm im Pm φ`, for
  - commutative group schemes `TGL k` with `iGL k : (TGL k).toGrp ⟶ GL_{c.width k}` and
    submodules `PiGL k` of `QuotientL2 K GL_{c.width k} (TGL k) (iGL k) ν_k`,
  - a commutative group scheme `Tm` with `im : Tm.toGrp ⟶ G_-` and a submodule `Pm` of
    `QuotientL2 K G_- Tm im ν_-`, where each `ν_k` and `ν_-` is the pushforward of the
    norm-one rational quotient measure along `normOneToPositiveQuotient`, as in
    `positiveRationalQuotientHaarMeasure`,
  - `φ : G(𝔸_K) → ℂ`;

  is the conjunction of

  1. `φ(p(y) x) = φ(x)` for every `y ∈ N_P(𝔸_K)` and `x ∈ G(𝔸_K)`, where `p(y)` is the image of
     `y` under `chamberUnipotentHom K b n e` and `chamberParabolicHom K b n e`;
  2. for every `x ∈ G(𝔸_K)` there are `s : ℕ`, continuous functions `f α k` on the quotients of
     the `GL_{c.width k}` and `fm α` on that of `G_-` (`α : Fin s`), such that each `f α k`
     agrees `ν_k`-almost everywhere with an element of `PiGL k`, each `fm α` agrees
     `ν_-`-almost everywhere with an element of `Pm`, and for every family `g` of blocks and
     every `h ∈ G_-(𝔸_K)`

     `φ(ι_P(g, h) x) = δ_P(ι_P(g, h))^{1/2} · ∑_α (∏_k f α k [g k]) · fm α [h]`,

     with `ι_P(g, h) = chamberLeviPoint he (g, h)` read in `G(𝔸_K)` through
     `chamberParabolicHom K b n e`, `[·]` the classes in the quotients, and
     `δ_P^{1/2} = parameterPower K P (halfModulusParameter K P)`, the Library's character
     `m ↦ m^{ρ_P}`.

Condition 2 expresses the normalized slice pointwise as a finite sum of products
of continuous representatives. In this generality different continuous functions
can represent the same class. For example, with the trivial torus mapping to `GL₁`
the quotient retains the idele norm, but the measure is concentrated at norm one.

## Use

The globalization data supply split tori with central maps, injective restriction
of characters with finite-index image, and right-invariant Haar measure on each
norm-one group. For these affine groups of finite type, `haarQuotientMeasureRightInvariant`
and `haarQuotientMeasure_isOpenPosMeasure` give invariant quotient measures with
full support. Thus a continuous representative of a class is unique
(`haarContinuousL2ToLp_injective` in `Langlands.Automorphic.GroupSchemeQuotientL2`).
In this application the pointwise formula realizes the algebraic tensor product
of the continuous vectors in the specified inducing spaces.

The cuspidal representations `Π̇_k` of Arthur's Lemma 2.3.3 are
submodules of the Library's cuspidal subspace `fullAEL2CuspidalSubmodule` of the same `L²` space;
they enter as `PiGL k` through their images under the inclusion of that subspace. The discrete
representation `π̇_-` of Lemma 2.3.2
is a submodule of `QuotientL2` and enters as `Pm` directly.

## Scope

The definition requires no smoothness or `K`-finiteness of `φ`; statements that need them
assume them separately. Continuous representatives make the values `f α k [g k]` meaningful;
the vectors of the representations that are smooth automorphic forms have such representatives.
Only the split families `Sp_{2n}` and `SO_{2n+1}` are covered.
