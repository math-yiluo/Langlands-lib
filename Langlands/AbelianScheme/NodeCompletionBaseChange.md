# Completions at nodes under extension of the base field

The module `Langlands.AbelianScheme.NodeCompletionBaseChange` proves the
commutative-algebra core of the base change of ordinary double points
(`IsOrdinaryDoublePoint`, `Langlands/AbelianScheme/SemistableCurve.lean`)
along an extension of fields.

## Statement

`nonempty_adicCompletion_baseChange_nodeRing` has the following data:

- fields `K` and `k` with an algebra structure `K → k` (no further
  condition on the extension);
- a `K`-algebra `A`, a prime `p` of `A`, and a noetherian local ring `Aₚ`
  that is a localization of `A` at `p`, with a `K`-algebra structure
  compatible with `K → A → Aₚ`;
- a `K`-algebra isomorphism `e` from the completion of `Aₚ` at its maximal
  ideal to `NodeRing K = K[[u, v]]/(uv)`;
- a prime `q` of `k ⊗[K] A` whose inverse image under `a ↦ 1 ⊗ a` is `p`,
  and a local ring `Bq` that is a localization of `k ⊗[K] A` at `q`, with
  the `k`-algebra structure through `k ⊗[K] A`.

It concludes that the completion of `Bq` at its maximal ideal is isomorphic
to `NodeRing k = k[[u, v]]/(uv)` as a `k`-algebra.

## Implemented proof

The proof composes compatible systems of truncations
(`Langlands.RingTheory.AdicQuotientSystem`).

1. Over `K`: the maximal ideal of `Aₚ` and the maximal ideal of its
   completion (`QuotientPowEquiv.ofAdicCompletion`); the isomorphism `e`,
   which carries the maximal ideal onto the maximal ideal
   (`map_maximalIdeal_algEquiv`); and the truncations of `K[[u, v]]/(uv)`
   and `K[u, v]/(uv)` (`nodeMaximalQuotientPowEquiv`). This gives a system
   from the maximal ideal of `Aₚ` to `(u, v) ⊆ K[u, v]/(uv)`.
2. Residue field. Every element of `K[u, v]/(uv)` is congruent to a
   constant modulo `(u, v)`, so the first level of this system shows that
   every element of `Aₚ` is congruent to an element of `K` modulo its
   maximal ideal. Since the maximal ideal of `Aₚ` pulls back to `p`, every
   element of `A` is congruent to a scalar modulo `p`. Hence `p` is maximal
   (`isMaximal_of_forall_sub_algebraMap_mem`).
3. The extension `p (k ⊗[K] A)`. Every element of `k ⊗[K] A` is congruent
   to a scalar of `k` modulo `p (k ⊗[K] A)`
   (`tensor_forall_sub_algebraMap_mem`). So the prime `q`, which contains
   it, equals it (`eq_of_le_of_forall_sub_algebraMap_mem`), and `q` is
   maximal.
4. Prepending the localization system of `A` at `p`
   (`QuotientPowEquiv.ofLocalization`) gives a system over `K` from `p` to
   `(u, v) ⊆ K[u, v]/(uv)`. Its base change to `k`
   (`QuotientPowEquiv.baseChange`) goes from `p (k ⊗[K] A)` to the
   extension of `(u, v)` in `k ⊗[K] K[u, v]/(uv)`.
5. Over `k`: the localization system of `k ⊗[K] A` at `q` (inverted), the
   equality `q = p (k ⊗[K] A)`, the base-changed system,
   `nodePolynomialTensorQuotientPowEquiv`, and `nodeMaximalQuotientPowEquiv k`
   give a system from the maximal ideal of `Bq` to the maximal ideal of
   `k[[u, v]]/(uv)`.
6. `k[[u, v]]/(uv)` is complete for its maximal ideal
   (`isAdicComplete_nodeRing`), so `QuotientPowEquiv.completeEquiv` gives
   the isomorphism.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2 (printed p. 246, PDF
p. 253), define an ordinary double point of a curve over an algebraically
closed field by the completed local ring `K[[u, v]]/(uv)`. The usual
argument computes the completed local ring after base change as
`K[[u, v]]/(uv) ⊗̂_K k ≅ k[[u, v]]/(uv)`. The implemented proof replaces
the completed tensor product by its truncations: at each level, the local
ring of `k ⊗[K] A` at `q` modulo the `n`-th power of its maximal ideal is
`k ⊗[K] (A ⧸ p ^ n)`. The residue field condition, which makes `q` the
only point over `p`, is derived from the isomorphism `e`.
