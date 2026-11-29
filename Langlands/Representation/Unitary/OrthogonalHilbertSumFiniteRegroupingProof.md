# Regrouping a Hilbert sum along finite fibres: proof

Module `Langlands.Representation.Unitary.OrthogonalHilbertSumFiniteRegroupingProof`.
Namespace `Langlands.Analysis`. Universe parameters `uK` (the scalar field), `uH`
(the Hilbert space), `uI` (the original index type) and `uB` (the labels).

The module contains one theorem,

```lean
theorem orthogonalHilbertSumFiniteRegrouping :
    OrthogonalHilbertSumFiniteRegroupingStatement.{uK,uH,uI,uB}
```

It proves the statement
[OrthogonalHilbertSumFiniteRegroupingStatement](OrthogonalHilbertSumFiniteRegroupingStatement.md)
and adds no hypothesis. The statement takes an internal Hilbert sum of complete
subspaces `P i` of `H` and a labelling `label : I → B` with finite fibres. It sets
`Q b = ⨆ (i : {i // label i = b}), P i`. The conclusion has three parts. The `Q b`
form an internal Hilbert sum. Every linear map preserving each `P i` preserves each
`Q b`. Each `Q b` is closed, and its orthogonal projection is
`∑ (i : {i // label i = b}), (P i).starProjection`. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## The proof

1. **The fibre projection.** For each label `b`, `fibreProjection b` is the finite
   sum of the continuous linear maps `(P i).starProjection` over the fibre of `b`.
   Its values lie in `Q b` (`hRange`). Each `(P i).starProjection x` lies in `P i`,
   which lies in `Q b` (`le_iSup`). A finite sum of elements of `Q b` lies in `Q b`.
2. **Orthogonality inside a fibre.** Distinct indices of one fibre are distinct
   indices of `I`. The original sum is an orthogonal family, so the subspaces of one
   fibre form an orthogonal family (`hFibre`, by `OrthogonalFamily.of_pairwise`).
3. **Closedness.** As a set, `Q b` equals `{x | fibreProjection b x = x}`. If
   `x ∈ Q b`, the finite projection formula `OrthogonalFamily.sum_projection_of_mem_iSup`
   of step 2 gives `fibreProjection b x = x`. Conversely, a fixed vector is a value of
   `fibreProjection b`, so it lies in `Q b` by step 1. This set is the equalizer of
   the continuous maps `fibreProjection b` and the identity, so it is closed
   (`isClosed_eq`). Closedness makes each `Q b` complete, so its orthogonal
   projection exists.
4. **The new Hilbert sum** (`IsHilbertSum.mkInternal`).
   - *Orthogonality:* for labels `b ≠ c`, an index of the fibre of `b` and one of the
     fibre of `c` are distinct, because their labels differ. So `P i ⟂ P j` by
     orthogonality of the original family. `Submodule.isOrtho_iSup_left` and
     `Submodule.isOrtho_iSup_right` transfer this to `Q b ⟂ Q c`.
   - *Density:* the original Hilbert sum gives `(⨆ i, P i).topologicalClosure = ⊤`.
     It comes from `OrthogonalFamily.range_linearIsometry` and surjectivity of the
     isometry of the Hilbert sum. Every `P i` lies in `Q (label i)`, so
     `⨆ i, P i ≤ ⨆ b, Q b`. Monotonicity of the topological closure
     (`Submodule.topologicalClosure_mono`) gives `(⨆ b, Q b).topologicalClosure = ⊤`.
5. **Invariance.** Let `T` preserve every `P i`. Then each `P i` of the fibre of `b`
   lies in `(Q b).comap T`, because `T` maps `P i` into `P i ≤ Q b`. The supremum
   property (`iSup_le`) gives `Q b ≤ (Q b).comap T`.
6. **The projection formula.** Write `y = (Q b).starProjection x`, so `y ∈ Q b`. By
   the finite projection formula of step 2, `y` is the sum over the fibre of
   `(P i).starProjection y`. For each `i` in the fibre, `P i ≤ Q b`. So
   `Submodule.starProjection_comp_starProjection_of_le` gives
   `(P i).starProjection ((Q b).starProjection x) = (P i).starProjection x`. Summing
   gives the stated formula. An empty fibre gives the zero subspace and the empty
   sum, which is the zero map.

The witness for the closedness clause is the closedness proof of step 3. The
statement's projection clause builds the completeness of `Q b` from this witness
(`IsClosed.completeSpace_coe`), and so does the proof.

## Source

Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
Corollary 9.1.3 and (9.5), printed p. 241 (PDF p. 253), groups the irreducible
cuspidal summands by isomorphism class into isotypic subspaces of finite
multiplicity. The proof of Theorem 9.7.3 at (9.40), printed p. 266 (PDF p. 278),
uses the finite sum of the copies in one class. This module proves the
Hilbert-space regrouping behind that step for any finite-fibre labelling. The proof
is internal and uses only Mathlib's orthogonal projections and Hilbert sums.

## Imports

| Module | Used for |
| --- | --- |
| `Langlands.Representation.Unitary.OrthogonalHilbertSumFiniteRegroupingStatement` | The target statement; through its imports Mathlib's `IsHilbertSum`, `OrthogonalFamily` and `Submodule.starProjection` |
