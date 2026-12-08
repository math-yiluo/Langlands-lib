# Admissibility of archimedean block inductions

## Statement

`inducedAdmissibilityFor` proves `InducedAdmissibilityFor F` for every
`RCLike` field `F`. `inducedAdmissibility` proves `InducedAdmissibility`, the
conjunction over `ℝ` and `ℂ`. Both statements are defined in
`Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs`.
The statement says: if every block `π_i` of a block shape `B` has an
admissible `(𝔤, K)`-module (`IsAdmissibleGKModule (π i).gkRep`), then so does
the block induction `I(π, s)` (`IsAdmissibleGKModule (inducedRep π s)`), for
every `s`. Admissibility means that, for every continuous representation
`τ : K → M_d(ℂ)`, the space `gkIntertwiners` of `K`-maps `(ℂ^d, τ) → I(π, s)` is
finite-dimensional.

This is the admissibility of parabolically induced Harish-Chandra modules. The
classical proof goes through compact Frobenius reciprocity (N. Wallach, *Real
Reductive Groups I*, 1988, §§5.2.1–5.2.2). The Lean proof is a
finite-dimensional form of that argument.

## Auxiliary results

- `finiteDimensional_of_partialEval_mem`: let `V` be a space of functions on
  a finite product `∏_i X_i`. Suppose every partial evaluation
  `x ↦ φ(m[i ↦ x])` of every `φ ∈ V` lies in a finite-dimensional space
  `E_i`. Then `V` is finite-dimensional. The proof takes evaluation
  coordinates `(p_i(a), e_{i,a})` of each `E_i` (`exists_evaluationCoordinates`
  in `CompositionEvaluation`). It shows that the linear map
  `φ ↦ (φ((p_i(b_i))_i))_b` is injective on `V`. If all these values vanish,
  then induction on a finite set `T` of coordinates shows that `φ` vanishes at
  every point. At each step, a function of `E_j` that vanishes at the points
  `p_j(a)` is zero. If some `E_i` is zero, then `V` is zero directly.
- `blockUnitary i`: the embedding `k ↦ L(1, …, k, …, 1)` of `K_{n_i}` into
  `K` through the `i`-th block of the block diagonal embedding, as a monoid
  homomorphism. `continuous_blockUnitary` proves its continuity, from that of
  `leviEmbeddingContinuous`.
- `compactRestriction_intertwiner_apply`: for a `K`-map `T`, the compact
  picture of `T x` at `k` is the value at the identity of the compact picture
  of `T(τ(k) x)`.

## Proof

Fix `s`, `d` and a continuous `τ`. For each block `i`, the representation
`τ_i = τ ∘ blockUnitary i` of `K_{n_i}` is continuous. So the space `H_i` of
`K_{n_i}`-maps `(ℂ^d, τ_i) → π_i` is finite-dimensional by the admissibility
of `π_i`. The values `A(e_j)` of the maps `A ∈ H_i` on the standard basis span
a finite-dimensional space `E_i` of functions on `GL_{n_i}(F)`, and `E_i`
contains every value `A(x)`. Let `V` be the space of functions on the Levi
whose partial evaluations in every block `i` lie in `E_i`. It is
finite-dimensional by `finiteDimensional_of_partialEval_mem`.

For a `K`-map `T` and `x ∈ ℂ^d`, let `S(x)` be the compact picture of `T x`
at the identity, the function `m ↦ χ_s(m)⁻¹ (T x)(m)` on the Levi. Fix a block
`i` and a Levi point `m`. The partial evaluation `x ↦ (S x)(m[i ↦ ·])` takes
values in the `K_{n_i}`-finite functions of `π_i`
(`exists_partialEval_compactRestriction_le` in `CompositionGrowth`). It is a
`K_{n_i}`-map from `τ_i`: by `compactRestriction_intertwiner_apply` and
`rightTranslation_partialEval_compactRestriction`, replacing `x` by
`τ_i(k₁) x` right-translates the partial evaluation by `k₁`. Hence it lies in
`H_i`, its values lie in `E_i`, and `S(x) ∈ V`.

The linear map `T ↦ (S(e_j))_j` into `V^d` is injective. If two `K`-maps
agree there, then `S` agrees on all `x` by linearity. By
`compactRestriction_intertwiner_apply`, the compact pictures of `T x` agree at
every `k ∈ K`. The compact picture is injective (`compactRestriction_injective`
in `CompactRestriction`), so the two maps agree. Hence the space of `K`-maps
embeds in the finite-dimensional space `V^d`.
