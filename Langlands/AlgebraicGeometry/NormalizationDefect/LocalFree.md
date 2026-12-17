# The invariant defect over a local ring when the outer group acts freely

This module adapts the local comparison of `Langlands.AlgebraicGeometry.NormalizationDefect.Local`
to a group \(G=W\rtimes D\) whose outer factor \(D\) moves every geometric point of every
geometric fibre. In this case only the order of \(W\) has to be a unit on the local ring, not
the order of \(G\). This is the free case of the local step in the proof of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemme 5.6.1. The reduction to \(W\) is internal: it
combines the induced-representation count of `Langlands.AlgebraicGeometry.NormalizationDefect.Induced`
with the splitting `deck_projections` of `Langlands.AlgebraicGeometry.NormalizationDefect.DeckSections`.

## Setting

Let \(y:Y\to A\) carry an action \(\rho\) of \(W\rtimes D\) over \(A\). Let \(b\) be a morphism
from \(\operatorname{Spec}R\) to \(A\), with \(R\) a local ring, and let `M` be an
`EquivariantNormalizationFamily ρ b`. `space M` is the finite free \(R\)-module of global
sections of the normalization quotient over \(\operatorname{Spec}R\), and `act M` is the
action of the group on it. \(L\) is a finite free \(\mathbb Z\)-module with an action \(\kappa\).

## Declarations

- `diagonal_inl` says that restricting `diagonal κ a` to \(W\) is the same as `diagonal`
  built from the restrictions of \(\kappa\) and \(a\) to \(W\).
- `rankW M κ` is the \(R\)-rank of the vectors of
  \(\operatorname{Hom}_R(R\otimes_{\mathbb Z}L,R)\otimes_R\) `space M` fixed by \(W\).
- `linear_mul` says that the action on the sections of the normalization quotient of a
  geometric fibre, built from a lift \(\sigma\) of the fibre action, is multiplicative.
- `eq_rankW`: let \(K\) be an algebraically closed field and \(\psi:R\to K\) a ring map. Assume
  \(|W|\) is a unit in \(R\), both the family and its fibre at \(\psi\) are reduced curve
  families, and every element of \(G\) fixing a \(K\)-point of the fibre lies in \(W\). Then
  \(|D|\cdot n=\) `rankW M κ` for every value \(n\) in `fibreNormalizationDefects` at that
  fibre.
- `local_constancy_free`: under the same hypotheses at every geometric point of \(A\), the
  value of `fibrewiseNormalizationDefect` at every geometric point of
  \(\operatorname{Spec}R\) equals `rankW M κ / |D|`.

## Proofs

In `eq_rankW`, a value \(n\) comes from a normalization \(\xi\) of the fibre with a lift
\(\sigma\) of the action. Call \(c\) the resulting action on the \(K\)-space \(N\) of sections
of its normalization quotient. Then \(n\) is the dimension of the \(G\)-fixed vectors of
`diagonal κ c`. The proof has three steps.

1. `specialize` from `Local` gives an isomorphism from \(K\otimes_R\) `space M` to \(N\) that
   intertwines the two actions. Applying `diagonal_rank` to the group \(W\) shows that the
   dimension of the \(W\)-fixed vectors of `diagonal κ c` equals `rankW M κ`. This step only
   needs \(|W|\) to be a unit. `diagonal_inl` matches the two descriptions of the
   restricted action.
2. The stabilizer hypothesis is the hypothesis of `deck_projections` for the second projection
   of the semidirect product. That theorem gives projections \(e_d\) on \(N\) indexed by
   \(D\), which form a `Splitting` of \(c\). `Splitting.diagonal` turns it into a splitting of
   `diagonal κ c`.
3. \(N\) is finite dimensional because it is isomorphic to \(K\otimes_R\) `space M`.
   `finrank_fixedW_eq` then shows that the dimension of the \(W\)-fixed vectors is \(|D|\)
   times that of the \(G\)-fixed vectors, that is \(|D|\cdot n\).

For `local_constancy_free`, write the geometric point as \(\operatorname{Spec}\psi\). The
defect is the infimum of a set of values. This set is nonempty by `defects_nonempty`, so
the infimum is one of its values. `eq_rankW` then gives \(|D|\) times it, and dividing by
\(|D|>0\) finishes the proof.
