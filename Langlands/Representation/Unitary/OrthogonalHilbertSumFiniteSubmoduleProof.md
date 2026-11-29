# Finite support in a projection-stable finite-dimensional submodule

The module proves `Langlands.Analysis.orthogonalHilbertSumFiniteSubmodule`,
whose type is exactly
`Langlands.Analysis.OrthogonalHilbertSumFiniteSubmoduleStatement`, with the
universes of the index type and of the Hilbert space left independent. Write
`P i` for the orthogonal projection `(V i).starProjection` of `E` onto the
complete summand `V i`, and call an index *active* when `W ⊓ V i ≠ ⊥`.

## Finiteness and the cardinality bound

For each active index the proof chooses a nonzero vector `w i` of `W` lying
in `V i`, regarded as an element of the finite-dimensional space `W`. The
orthogonal family underlying the Hilbert sum (`IsHilbertSum.OrthogonalFamily`)
makes `V i` and `V j` orthogonal for distinct indices, so the chosen vectors
are pairwise orthogonal. Mathlib's
`linearIndependent_of_ne_zero_of_inner_eq_zero` then makes the family
linearly independent in `W`. A linearly independent family in a
finite-dimensional space has finitely many members
(`LinearIndependent.finite`), and their number is at most the dimension
(`LinearIndependent.fintype_card_le_finrank`). The finite set `s` of the
statement is the set of active indices; by construction `i ∈ s` exactly when
`W ⊓ V i ≠ ⊥`, and `s.card ≤ finrank ℂ W`.

## The finite projection formula

Let `x` be a vector of `W`. The isometric equivalence
`IsHilbertSum.linearIsometryEquiv` gives the square-summable coordinates
`c i ∈ V i` of `x`, and `IsHilbertSum.hasSum_linearIsometryEquiv_symm`
says that `∑ i, c i` converges unconditionally to `x`. Applying the
continuous linear map `P i` to this convergent sum, `P i` fixes `c i`, which
lies in `V i`, and sends `c j` to zero for `j ≠ i`, because `V j` is
orthogonal to `V i` (`Submodule.starProjection_apply_eq_zero_iff`). By
uniqueness of limits, `P i x = c i`, so `∑ i, P i x` converges to `x`.

Stability of `W` under the projections puts `P i x` in `W ⊓ V i`. For an index
outside `s` this intersection is zero, so `P i x = 0`. Hence the unconditional
sum equals the finite sum over `s` (`tsum_eq_sum`), and
`∑ i ∈ s, P i x = x`.

## The submodule equality

Each `W ⊓ V i` lies in `W`, which gives `⨆ i, W ⊓ V i ≤ W`. Conversely a
vector `x` of `W` equals the finite sum `∑ i ∈ s, P i x`, whose terms lie in
the submodules `W ⊓ V i`. Therefore `x` belongs to their algebraic supremum,
with no closure taken.

## Source

The statement abstracts a step of the number-field case of the proof of
Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
Theorem 9.7.3, after (9.43), printed pp. 266–267 (one-based PDF
pp. 278–279), registered source
`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
There, the square-integrable cuspidal vectors fixed by a compact open
finite-level subgroup, of a finite set of archimedean compact types and
annihilated by a finite-codimension ideal of the centre of the enveloping
algebra lie in a finite-dimensional space of cuspidal automorphic forms
(Theorem 6.3.4). The book states that this finite dimensionality implies
that these vectors form the direct sum of their intersections with the
summands `L²_cusp(π)`, and gives no separate argument for this
implication. The orthogonality, coordinate and projection argument above
supplies it in the abstract setting of an internal Hilbert sum. The October
2026 author errata, registered as `getz-hahn-2024-errata-2026-10`, SHA-256
`e641ec2a5485443f792935afe5ae4940323755968f784ce290a96d9cd76fc1c2`, contain
no entry for Theorem 9.7.3.
