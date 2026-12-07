# Reduction of the archimedean Proposition I.9 to Lemma I.8 and its dual

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHeadProductReduction`,
namespace `Langlands.NormalizedIntertwining.Archimedean`. It contains three `Prop`-valued
definitions and no proofs. The source is Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`, PDF page = printed
page − 603), §I.8, Lemma (printed pp. 633–638), and §I.9, Proposition and its proof (printed
p. 638), for `F = ℝ` and `F = ℂ`.

The setting is that of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs` and its page:
blocks, the `(𝔤, K)`-modules `I(π, s)` of block inductions (`inducedKFinite`, `inducedRep`,
`inducedLie`), their maps `InducedMap`, discrete series blocks (irreducible admissible with
`IsDiscreteSeriesBlock S δ t` for some `t`, MW §I.3), and blocks `J` with
`IsSegmentQuotient J δ k _ rfl a`, which realize MW's `J(δ, a, a + k)`. Write `π[x]` for the twist
by `|det|^x` and `×` for normalized parabolic induction. Each `…For F S` is stated for one
archimedean parameter system `S`, and the matching `…Statement` is the conjunction of the cases
`realParameterSystem` and `complexParameterSystem`.

## `DiscreteSeriesSegmentReverseEmbeddingFor`

The data are those of `DiscreteSeriesSegmentDiagramFor`. Let `π_1, …, π_m` be discrete series
blocks, `π_i` of `GL_{n_i+1}(F)`, let `k_i ∈ ℕ`, `x_i ∈ ℝ`, and let `J_i` be a block with
`IsSegmentQuotient (J i) (π i) (k i) _ rfl (x i)`, so that `J_i` realizes
`J(π_i, x_i, x_i + k_i)`. Put `μ_i = x_i + k_i / 2`, `r = ∑ᵢ (k_i + 1)`, and let
`λ = segmentParameter k μ ∈ ℂ^r` list the exponents `(x_i + k_i, x_i + k_i − 1, …, x_i)` of
`J_i`, segment after segment, for the family `segmentBlocks k π` of `r` blocks with `k_i + 1`
consecutive copies of `π_i`. Let `I(J, 0)` be the induction `J_1 × ⋯ × J_m` (`inducedKFinite J 0`
on `segmentBlockShape n k`). Assume

- `μ_i − μ_j < 1` for `i < j`.

Let `w' ∈ S_r` be such that `λ' = w'^{-1} λ`, the parameter with `λ'_j = λ_{w'(j)}`
(`permutedParameter`), has decreasing real parts (`Antitone`), and put
`π' = w'^{-1}(segmentBlocks k π)` (`permutedBlocks`). Let `w₀ = Fin.revPerm` be the
order-reversing permutation of the `r` positions. Then there is an injective map of
`(𝔤, K)`-modules

`ι : I(J, 0) → I(w₀π', w₀λ')`,

where `I(w₀π', w₀λ')` is the induction of the same discrete series blocks with their exponents
in increasing order.

### Provenance

Derived from MW §I.8 and §I.9. In the proof of Proposition I.9 (printed p. 638), MW reindex the
`δ_i[e]` occurring in `J_1, …, J_m` as `δ_(1)[v_1], …, δ_(r)[v_r]` with `v_1 ≥ ⋯ ≥ v_r`, put
`I = δ_(1)[v_1] × ⋯ × δ_(r)[v_r]` and `J = J_1 × ⋯ × J_m`, and deduce from Lemma I.8 that `J` is
a quotient of `I`. For step (4) they apply this to the triples `(δ̃_i, −b_i, −a_i)`, "qui
vérifient les mêmes hypothèses", and dualize. The present statement is that dualized
surjection.

- Lemma I.8 for the contragredient data gives a surjection from
  `δ̃_(r)[−v_r] × ⋯ × δ̃_(1)[−v_1]` (exponents `−v_j` in decreasing order) onto
  `J̃_1 × ⋯ × J̃_m`, where `J̃_i`, the contragredient of `J_i`, realizes
  `J(π̃_i, −x_i − k_i, −x_i)`.
- Passing to contragredients (`K`-finite duals) reverses the arrows of admissible
  `(𝔤, K)`-modules. The contragredient of a normalized induction is the normalized induction
  of the contragredients. The result is an injection of `J` into
  `δ_(r)[v_r] × ⋯ × δ_(1)[v_1]`, which is `I(w₀π', w₀λ')`.

The hypothesis is the one that Lemma I.8 requires of the contragredient data. These data have
positions `x̃_i = −x_i − k_i` and centres `μ̃_i = x̃_i + k_i / 2 = −μ_i`. Condition (c) of
`DiscreteSeriesSegmentDiagramFor` for them at `s = 0` reads `−1 < μ̃_i − μ̃_j = μ_j − μ_i`,
that is `μ_i − μ_j < 1`. Condition (a) holds for any ordering of their exponents by decreasing
real part, and (b) holds for `σ = 1`. When some exponents coincide, the permutations `w'`
allowed here differ only in the order of blocks with equal exponents, and each of them comes
from an admissible ordering of the contragredient data. The derivation passes through
contragredients of block inductions and of segment quotients, which these definitions do not
involve. This is why the dual form is stated separately and not derived from
`DiscreteSeriesSegmentDiagramFor`.

For the triples of §I.11 (printed p. 642), with `k_i = k` and `x_i = v_i + a` for
`|v_i| < 1/2`, one has `μ_i − μ_j = v_i − v_j`, and `|v_i − v_j| < 1`.

## `DiscreteSeriesSegmentReverseEmbeddingStatement`

`DiscreteSeriesSegmentReverseEmbeddingFor ℝ realParameterSystem` and
`DiscreteSeriesSegmentReverseEmbeddingFor ℂ complexParameterSystem`.

## `SegmentHeadProductIrreducibleReductionStatement`

`DiscreteSeriesSegmentDiagramStatement → ReverseInducedKernelStatement →
DiscreteSeriesSegmentReverseEmbeddingStatement → SegmentHeadProductIrreducibleStatement`.

The hypotheses are MW Lemma I.8 (ii) for discrete series (`DiscreteSeriesSegmentDiagramStatement`,
module `Archimedean.GenericSegmentInputs`), the vanishing on proper submodules of every
`(𝔤, K)`-map from a standard module of discrete series to its reversed induction
(`ReverseInducedKernelStatement`, module `Archimedean.ReverseInducedKernel`), and the dual form
above. The conclusion is MW Proposition I.9 for the triples `(δ_l, v_l + a, v_l + b)` of §I.11
(`SegmentHeadProductIrreducibleStatement`, module `Archimedean.GenericSegmentInputs`).

### Provenance

Derived from the proof of MW Proposition I.9 (printed p. 638). There MW show that `J` has a
unique irreducible quotient, the Langlands quotient `L` of `I`, which occurs in `J` with
multiplicity one. They also show that `L` is a submodule of `J`, and conclude `J = L`. The
reduction follows the same route.

- Lemma I.8 at `s = 0` with `σ = 1` and `w'` ordering `λ(0)` decreasingly gives the
  surjection `I(π', λ'(0)) → I(J, 0)`: the operator `A₃` and the injective `E(0)` have the
  same image. It also gives `I(J, 0) ≠ 0`, since `N_σ(0) ≠ 0`.
- The dual form gives an embedding of `I(J, 0)` into the reversed induction.
- The kernel property encodes MW's uniqueness and multiplicity-one assertions for the
  standard module `I(π', λ'(0))`.

For the data of §I.11 the hypotheses of the diagram and of the dual form hold because
`|v_l − v_{l'}| < 1`.
