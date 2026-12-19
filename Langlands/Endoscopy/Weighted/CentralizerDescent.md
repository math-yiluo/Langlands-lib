# Descent of the twisted weight to a centralizer

This file proves the Euclidean form of the lemma of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.3, p. 143:
\[
  v^{\tilde G}_{\tilde M}(x)=\sum_{L\in\mathcal L^{G}(R)}
    d^{\tilde G}_R(\tilde M,L)\,v^{Q_L}_R(x),\qquad x\in G_\eta(F).
\]
Waldspurger's proof restricts a \((G,R)\)-family to
\(i\mathfrak a^*_{\tilde M}\) and applies Arthur's descent formula for
\((G,M)\)-families. Here both weights are volumes of projected convex
hulls, and the descent is the projection formula
`WeightProjectionStatement` (module
`Langlands.Endoscopy.Weighted.WeightProjection`).

## The right side

`descentWeight R b z a ξ H` is the sum over the Levi spaces `L` of `a`
(`GMFamily.leviSpaces`) of `dDescent b z a L` times
`twistedWeight (leviRoots R Q_L) a (fun S => H (Q_L ∪ S))`, where
\(Q_L\) is `descentSection R b z ξ L`. The coefficient `dDescent` is
Arthur's \(d^{\tilde G}_R(\tilde M,L)\), with `b` for
\(\mathfrak a_{\tilde M}\) and `z` for \(\mathfrak a_{\tilde G}\). The
face \(Q_L\) is Arthur's \(Q_L\), selected by the general-position
offset \(\xi\) (`IsTransverseOffset`). The weight of the Levi component
of \(Q_L\) at \(S_L\mapsto H_{Q_L\cup S_L}\) is \(v^{Q_L}_R\): the chambers
\(S\subset Q_L\) are the sets \(Q_L\cup S_L\) (see
`faceWeight_eq_projectedWeight` in
`Langlands.Endoscopy.Weighted.CentralizerWeight`).

## Results

- `faceSpace_descentSection`: if `dDescent b z a L ≠ 0` and `ξ` is
  transverse, the descent section at `L` is a face of `a` whose space is
  `L`. The proof uses the unique descent point of `L`
  (`GMFamily.existsUnique_descentPoint`). Its face space contains it, so
  by transversality it spans `a` together with `b`. A dimension count
  with the bijectivity criterion `GMFamily.dDescent_ne_zero_iff` then
  gives equality with `L`.
- `leviFaceWeight_eq_twistedWeight`: the weight `leviFaceWeight` of a face
  at its own space is the Levi weight of the restricted heights.
- `twistedWeight_eq_sum_descent`: if the twisted heights lie under the
  centralizer heights (`HeightsUnder`), both negative height families are
  positive orthogonal, `centralSpace R' ≤ centralSpace R` and `ξ` is
  transverse, then `twistedWeight R' b H' = descentWeight R b (centralSpace R') a ξ H`.
  The twisted weight is first the projected weight of the centralizer
  heights (`twistedWeight_eq_projectedWeight_of_heightsUnder`). The
  projection formula then expands it as a sum. In each term with nonzero
  coefficient the face weight is the Levi weight.
- `CentralizerHeightData.twistedWeight_eq_descentWeight`: the same formula
  for the heights of a point `x` of the centralizer and of its image in the
  twisted group, given by `CentralizerHeightData` in
  `Langlands.Endoscopy.Weighted.CentralizerHeight`.

The theorems take `WeightHullStatement` and `WeightProjectionStatement`
as hypotheses `hW` and `hP`. This file does not prove them. Positivity of
the negative heights is also a hypothesis.
