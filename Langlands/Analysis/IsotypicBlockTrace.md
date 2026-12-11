# Traces along a decomposition into finite-dimensional invariant blocks

Module: `Langlands.Analysis.IsotypicBlockTrace`, namespace
`Langlands.Analysis.IsotypicBlockTrace`.

This internal module expresses the operator trace of a trace-class operator `T` on a Hilbert
space `E` as the sum of the traces of finite-dimensional blocks. The blocks belong to a
decomposition of a dense subspace into invariant pieces under a compact group. The model case
is the space of `K`-finite vectors of a representation, cut into its isotypic components. This
is the expansion of the trace used in the proof of Knapp, *Representation Theory of Semisimple
Groups* (1986), Proposition 10.5, printed p. 336: the trace of `π(f)` is the sum, over the
`K`-types, of the traces of the finite-dimensional compressions of `π(f)` to the isotypic
components.

When the representation is not unitary, the isotypic components need not be orthogonal for the
given inner product. The module therefore works with the `K`-averaged inner product of
`Langlands.Analysis.CompactAveragedInner`, for which they are orthogonal. The block maps
`ℓ i : E → range (p i)` are the orthogonal projections for that inner product. They are bounded
for the original norm and extend the projections `p i` on the dense subspace.

## Block families

`IsBlockFamily ρ p` (for a representation `ρ` of a group `K` on a complex vector space `V` and
endomorphisms `p i` of `V`, `i ∈ I`) collects the hypotheses:

- `idem`, `orth`: the `p i` are idempotents with `p i ∘ p j = 0` for `i ≠ j`;
- `fin`: each range `range (p i)` is finite-dimensional;
- `comm`: each `p i` commutes with every `ρ k`;
- `sub`: each `p i` maps every `ρ`-stable subspace into itself;
- `sum`: every `v` is `∑_{i ∈ s} p i v` for some finite set `s`.

`IsBlockFamily.conj hp e he` transports a block family along an equivariant linear
isomorphism `e : V ≃ V'`, as `e ∘ p i ∘ e⁻¹`; `range_conj` computes the ranges.

## Main results

- `starProjection_map_range_apply`: let `J : V → F` be a linear map into an inner product space
  with `J ∘ ρ k = τ k ∘ J`, where the `τ k` preserve the inner product. If `p` is an idempotent
  satisfying `comm` and `sub`, the orthogonal projection onto `J (range p)` sends `J v` to
  `J (p v)`. Proof: if `P (J v) = J (p z)`, then `v - p z` lies in
  `N = J⁻¹ (J (range p))^⊥`. Since the `τ k` are isometries, `N` is `ρ`-stable, so
  `p v - p z ∈ N` by `sub`. But `J (p v - p z) ∈ J (range p)`, so it is zero.
- `isOrtho_map_range`: under the same hypotheses, if `p ∘ q = 0` then `J (range p)` and
  `J (range q)` are orthogonal.
- `exists_hasSum_blockTrace μ σ hσ M hM ρ hρ p hp T hT`: let `σ` be a jointly continuous
  representation of a compact group `K` on `E`, and `μ` a left-invariant Borel probability
  measure on `K`. Let `M ⊆ E` be a dense subspace, `ρ` a representation of `K` on `M`
  restricting `σ`, and `p` a block family for `ρ`. For every trace-class `T` there are bounded
  maps `ℓ i : E → range (p i)` with `ℓ i m = p i m` for `m ∈ M`, such that the traces of the
  blocks `ℓ i ∘ T ∘ (range (p i) ↪ E)` sum (`HasSum`) to `operatorTrace T`.
- `trace_block_eq q₁ q₂ e hq ℓ₁ ℓ₂ hℓ₁ hℓ₂ T₁ T₂ hT`: comparison of blocks in two spaces. Let
  `q₁`, `q₂` be endomorphisms with finite-dimensional ranges of subspaces `M₁ ⊆ E₁`,
  `M₂ ⊆ E₂`, matched by a linear isomorphism `e : M₁ ≃ M₂` (`q₂ ∘ e = e ∘ q₁`). Let `ℓ₁`, `ℓ₂`
  be bounded maps onto the ranges extending `q₁`, `q₂`. Suppose `ψ₁ (T₁ m) = ψ₂ (T₂ (e m))` for
  all `m ∈ M₁` whenever the continuous functionals satisfy `ψ₁ = ψ₂ ∘ e` on `M₁`. Then the
  blocks `ℓ₁ ∘ T₁` and `ℓ₂ ∘ T₂` have equal traces. Proof: `e` restricts to an isomorphism of
  the ranges (`LinearMap.trace_conj'`). Two vectors of the finite-dimensional range of `q₂`
  agree once every linear functional `φ` takes the same value on them. Apply the hypothesis to
  `ψ₁ = φ ∘ e ∘ ℓ₁`, `ψ₂ = φ ∘ ℓ₂`.

## Proof of `exists_hasSum_blockTrace`

Let `A : E ≃ E'` be the identity onto the averaged space `E' = AveragedSpace σ μ`
(`toAveragedL`), `J = A ∘ (M ↪ E)`, and `τ k = A σ(k) A⁻¹`, an isometry of `E'`
(`inner_toAveraged_map`). Put `S i = J (range (p i))`, a finite-dimensional, hence closed,
subspace of `E'`.

1. The `S i` are pairwise orthogonal (`isOrtho_map_range`). Their span contains `A M` by `sum`,
   and `A M` is dense since `M` is. So `(S i)` is an internal Hilbert sum of `E'`
   (`IsHilbertSum.mkInternal`).
2. `B = A T A⁻¹` is trace class with `operatorTrace B = operatorTrace T`, by
   `operatorTraceCyclicity` (`OperatorTraceProof`).
3. `hilbertSum_trace_hasSum` (`HilbertSumTraceProof`) expands `operatorTrace B` as the sum over
   `i` of the traces of the compressions `P_{S i} ∘ B ∘ (S i ↪ E')`. The finite-dimensional
   operator trace is the linear trace (`operatorTrace_eq_linearMap_trace`, from
   `Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace`).
4. Put `ℓ i = J⁻¹ ∘ P_{S i} ∘ A`, where `J⁻¹ : S i ≃ range (p i)` inverts `J`
   (`Submodule.equivMapOfInjective`). Then `ℓ i m = p i m` by `starProjection_map_range_apply`.
   Conjugating each compression by this isomorphism gives the block `ℓ i ∘ T` on
   `range (p i)`, with the same trace.
