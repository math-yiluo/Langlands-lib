# Splitting and descent of a weight to a centralizer

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, p. 1807,
decomposes the weight of a point \(\tilde\psi(g')\nu_F x\) of the ambient group
\(G\) at a point \(g'\) of the centralizer \(G'\):
\[
  v^G_M(\tilde\psi(g')\nu_F x)=\sum_{Q\in\mathcal F(M)}\ \sum_{S'\in\mathcal F^{Q'}(M')}
    d^Q_{M'}(M,S')\,v^{S'}_{M'}(g')\,
    u^G_Q\bigl(H_Q(\tilde\psi(g')\nu_F x)-\psi(H'_{Q'}(g'))_L\bigr).
\]
The proof writes the ambient \((G,M)\)-family as the product of the family
\(c_P(g')\) attached by §6.8 to the \((G',M')\)-family of \(g'\) and the
family of the height differences. It applies formula 4.7(3) to this product,
with the second family exponential, and then the descent formula 6.8(12) to
each number \(c^Q_M(g')\). This module proves the Euclidean form of the
displayed decomposition.

## Setting

Everything lives in one Euclidean space \(E\). The ambient arrangement is a
root set `R'` with Levi space `b` (\(\mathfrak a_M\)). The centralizer
arrangement is a root set `R ⊆ R'` with Levi space `a` (\(\mathfrak a_{M'}\)),
and `b ≤ a`. Heights follow the conventions of `twistedWeight` in
`Langlands.Endoscopy.Weighted.TwistedUnitIntegral`: `H' : Finset E → b` and
`H : Finset E → a` are families whose negatives are positive orthogonal sets
(`IsPositiveOrthogonalSet`).

- `H` plays the role of the heights \(H'_{P'}(g')\) of the centralizer point.
- `H'` plays the role of \(\psi(H'_{P'}(g'))_M\). The hypothesis
  `HeightsUnder R' R b a H' H` (from
  `Langlands.Endoscopy.Weighted.CentralizerWeight`) records the association
  \(P\mapsto P'\) of §6.8: the ambient height of a chamber is the projection to
  `b` of the centralizer height of any centralizer chamber above it.
- `K : Finset E → b` is an orthogonal set (`IsOrthogonalHeights`, no sign
  condition) and plays the role of the height differences
  \(H_P(\tilde\psi(g')\nu_F x)-\psi(H'_{P'}(g'))_M\). The ambient heights are
  `H' + K`.

## Definitions

- `centralizerFace R Q` is `R.filter (· ∈ Q)`, the positive roots of the
  centralizer in a face `Q` of the ambient arrangement. For `Q = posSet R' q`
  it is the face `posSet R q` (`centralizerFace_posSet`). This is Waldspurger's
  parabolic \(Q'\) attached to \(Q\).
- `splitDescentWeight R' R b a ξ H K` is the right side of the displayed
  formula. It is the sum over the faces `Q ∈ faces R' b` of
  \[
    \texttt{descentWeight}\ (\texttt{leviRoots}\ R\ Q')\ b\ \mathfrak a_{L_Q}\ a\
      (\xi\,Q)\ (S\mapsto H(Q'\cup S))
    \cdot u_Q(K_Q),
  \]
  with \(Q'=\) `centralizerFace R Q`, \(\mathfrak a_{L_Q}=\)
  `centralSpace (leviRoots R' Q)`, \(u_Q=\) `splittingFunction R' b Q` and
  \(K_Q=\) `faceHeight R' b K Q`. Here `descentWeight` (from
  `Langlands.Endoscopy.Weighted.CentralizerDescent`) is
  \(\sum_{S'}d^Q_{M'}(M,S')\,v^{S'}_{M'}\). Its terms are indexed by the Levi
  spaces of the arrangement `leviRoots R Q'` of \(L'_{Q'}\), with the faces
  \(S'\) selected by the offset `ξ Q`. Adding `Q'` to them gives the
  parabolics \(S'\in\mathcal F^{Q'}(M')\).

## Results

- `heightsUnder_face`: for a point `q ∈ b`, the relation `HeightsUnder`
  restricts from the whole arrangements to the Levi components of the face
  `posSet R' q` and of the centralizer face `posSet R q`. The proof perturbs
  `q` into a chamber with `exists_pos_perturb`, as in `union_mem_parabolics`.
- `isOrthogonalHeights_of_neg`: a family whose negative is a positive
  orthogonal set is an orthogonal set.
- `twistedWeight_add_eq_splitDescentWeight`: under the hypotheses above, and for
  offsets `ξ Q` that are transverse (`IsTransverseOffset`) for the arrangement of
  \(L'_{Q'}\),
  \[
    \texttt{twistedWeight}\ R'\ b\ (H'+K)=\texttt{splitDescentWeight}\ R'\ R\ b\ a\ \xi\ H\ K.
  \]
  The theorem takes `SplittingAtZeroStatement` (from
  `Langlands.Endoscopy.Weighted.HeightSplitting`), `WeightHullStatement` and
  `WeightProjectionStatement` as hypotheses. The proof first applies
  `twistedWeight_add_of_splitting`, which is formula 4.7(3) for two
  exponential families. For each face `Q = posSet R' q` it then applies
  `twistedWeight_eq_sum_descent` to the Levi components `leviRoots R' Q` and
  `leviRoots R (posSet R q)`. The central space of the first lies in the
  central space of the second because `leviRoots R (posSet R q)` is contained
  in `leviRoots R' (posSet R' q)`. Positivity restricts by
  `isPositiveOrthogonalSet_face`, and the heights stay under by
  `heightsUnder_face`.
