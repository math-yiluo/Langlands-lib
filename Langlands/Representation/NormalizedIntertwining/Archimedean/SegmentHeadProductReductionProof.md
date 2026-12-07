# Proof of the reduction of the archimedean Proposition I.9

Module
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHeadProductReductionProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`. It proves
`SegmentHeadProductIrreducibleReductionStatement` (module
`Archimedean.SegmentHeadProductReduction`): MW Lemma I.8 (ii) for discrete series
(`DiscreteSeriesSegmentDiagramStatement`), the kernel property of maps to the reversed
induction (`ReverseInducedKernelStatement`) and the dual form of Lemma I.8
(`DiscreteSeriesSegmentReverseEmbeddingStatement`) imply MW Proposition I.9 for the triples of
§I.11 (`SegmentHeadProductIrreducibleStatement`). The source is Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.9, printed p. 638
(`moeglin-waldspurger-1989-residual-spectrum`).

## Algebraic lemmas

These hold for `(𝔤, K)`-modules in the sense of `HarishChandraPair.coefficientIntertwiners`:
complex vector spaces with an action `ρ` of a group `K` and a Lie action `π` of a complex Lie
algebra `L`.

- `exists_coefficientIntertwiner_lift`. Let `e : V → Z` be linear and injective, and
  `a : U → Z` linear with every `a u` in the image of `e`. Assume `e v = a u` implies
  `e (ρ_V k v) = a (ρ_U k u)` and `e (π_V X v) = a (π_U X u)`. Then there is a map of
  `(𝔤, K)`-modules `p : U → V` with `e ∘ p = a`. The proof chooses `p u` with `e (p u) = a u`.
  Additivity, homogeneity and equivariance of `p` then follow from the injectivity of `e`.
- `isIrreducibleGKModule_of_surjective_of_injective`. Let `V` be nonzero, `p : U → V` a
  surjective and `ι : V → Y` an injective map of `(𝔤, K)`-modules. Assume `ι ∘ p` vanishes on
  every proper `(𝔤, K)`-submodule of `U`. Then `V` is irreducible (`IsIrreducibleGKModule`).
  For a `(𝔤, K)`-submodule `W ≠ V`, the preimage `p⁻¹(W)` is a `(𝔤, K)`-submodule. It is
  proper, since `p` is surjective. So `ι` vanishes on `p(p⁻¹(W)) = W`, and `W = 0` because
  `ι` is injective.

## Lemmas on block inductions

- `inducedRep_coe_eq` and `inducedLie_coe_eq`. The `K`-finite vectors of every block
  induction `I(π, s)` are functions on `GL_N(F)`. On them `K` acts by right translation and
  `ℂ ⊗_ℝ 𝔤𝔩_N(F)` through right derivatives, whatever `π` and `s` are. So two elements of two
  block inductions with the same underlying function have images with the same underlying
  function. For the Lie algebra the proof inducts on tensors, through `kFiniteLie_tmul` and
  `kFiniteDerivative_apply_coe`.
- `exists_inducedMap_injective_of_eq`. For equal parameters `s = s'`, the identity is an
  injective map `I(π, s) → I(π, s')`.
- `isIrreducibleGKModule_inducedRep_congr`. Take two block shapes with the same number of
  blocks and the same sizes, whose totals `N₁ = N₂` are equal but written differently. If the
  block induction at `0` over the first shape is irreducible, so is the one over the second.
  After substituting `N₁ = N₂`, the two shapes differ only in a proof.

## The main step: `segmentBlock_isIrreducibleGKModule`

Let `π_i` (`i < m`) be irreducible admissible discrete series blocks of `GL_{n_i+1}(F)` and
`J_i` blocks with `IsSegmentQuotient (J i) (π i) (k i) _ rfl (x i)`. Assume
`|μ_i − μ_j| < 1` for `i < j`, where `μ_i = x_i + k_i / 2`. Given the three hypotheses for one
parameter system `S`, the induction `I(J, 0)` over `segmentBlockShape n k` is irreducible.

1. `Tuple.sort` of `j ↦ −Re λ_j`, for `λ = segmentParameter k μ`, gives `w'` with
   `λ' = w'^{-1} λ` of decreasing real parts.
2. `DiscreteSeriesSegmentDiagramFor` is applied with `c = 1`, `σ = 1`, this `w'` and `s = 0`.
   Its parameter `μ(0)` is written `0 + μ_i`.
   - Condition (a) holds because the real parts of `λ'(0)` decrease.
   - Condition (b) holds because `segmentPosition` is increasing in the position within a
     segment (`finSigmaFinEquiv_apply`).
   - Condition (c) is `μ_i − μ_j > −1`.

   The holomorphy of `H₃` and of `N_σ` at `0` provides values `A₃` and `A_σ`. Then `A₃` and
   the injective `E(0)` have the same image, as functions on `GL_N(F)`, and `A_σ ≠ 0`.
3. Since `A_σ ≠ 0`, the space `I(J, 0)` is nontrivial.
4. `exists_coefficientIntertwiner_lift` with `e = E(0)` and `a = A₃` (both followed by the
   inclusion into functions on `GL_N(F)`) gives `p : I(π', λ'(0)) → I(J, 0)` with
   `E(0) ∘ p = A₃`. The compatibility conditions come from the equivariance of `E(0)` and
   `A₃` and from `inducedRep_coe_eq` and `inducedLie_coe_eq`. Since the image of `E(0)` lies
   in that of `A₃`, the injectivity of `E(0)` makes `p` surjective.
5. `DiscreteSeriesSegmentReverseEmbeddingFor`, under `μ_i − μ_j < 1`, gives an injective
   `ι : I(J, 0) → I(w₀π', w₀λ')`. Here `λ'` is written with `μ_i` in place of `0 + μ_i`.
   `exists_inducedMap_injective_of_eq` composes it with the identity onto the induction whose
   parameter is written as in the diagram.
6. `ReverseInducedKernelFor` applies to `I(π', λ'(0))`. Its blocks are among the `π_i`, and
   the real parts of `λ'(0)` decrease. It shows that the composite of `p`, `ι` and the
   identity vanishes on every proper `(𝔤, K)`-submodule. Since the identity is injective, so
   does `ι ∘ p`, and `isIrreducibleGKModule_of_surjective_of_injective` concludes.

## The statement: `segmentHeadProductIrreducibleFor_of_inputs`

Take the data of `SegmentHeadProductIrreducibleFor F S`: a block shape `C`, blocks `δ_l`,
reals `v_l` with `|v_l| < 1/2`, and `a`, `k`, `J`.

- Destructure the shape `C`. Substitute its total and write each size `C.size l` as
  `n_l + 1`, which is possible since sizes are positive.
- Then `scaledShape C (k + 1)` and `segmentBlockShape n (fun _ => k)` have the same blocks.
  Their totals are `(k + 1) ∑ (n_l + 1)` and `∑ (k + 1)(n_l + 1)`, equal by
  `Finset.mul_sum`. `isIrreducibleGKModule_inducedRep_congr` transfers irreducibility between
  them.
- `segmentBlock_isIrreducibleGKModule` applies with `π = δ`, `k_l = k` and
  `x_l = v_l + a`. Its condition is `|v_l − v_{l'}| < 1`, from `|v_l|, |v_{l'}| < 1/2`.

`segmentHeadProductIrreducibleReductionStatement` applies this to the real and the complex
parameter systems.
