# The face sum with the weights of the faces descended to the centralizer

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, pp. 1806–1807, writes the integral over a compact open
subgroup \(K\) of the weight \(v^G_M(\psi(g') s x)\) as a sum over the faces
\(Q\) of the ambient arrangement. Each term is a weight of the face times a
factor \(\Phi_Q(g')\) (the decomposition after (13)). The weight of each face
is then expanded by Arthur's descent formula 6.8(12) as a sum over Levi spaces
\(L\) of descent coefficients \(d_b(z_Q, \mathfrak a_H, L)\) times weights
\(v^{S_L}(g)\) of the centralizer. This module puts the two steps together.

The Library holds the two steps separately:

- `CentralizerChambers.offsetFaceSum` and
  `CentralizerChambers.integral_weight_vertex_eq_offsetFaceSum` (module
  `WeightFaceFactorSum`): the integral of the weight is
  \(\sum_{Q} \texttt{C.restrictedWeight g' Q} \cdot \texttt{C.offsetFactor Q K l₀ s g'}\),
  the sum over `faces R' b`;
- `Facet.descentFaceWeight` and `Facet.restrictedWeight_eq_sum_faceWeight`
  (module `WeightFaceDescent`): for a face `posSet R' q`, the restricted weight
  is \(\sum_L d_b(z, \mathfrak a_H, L)\) times the face weight of a rational
  parabolic `J L` of the realization `Y`.

## Notation

- `C : CentralizerChambers B₁ B₁' ψ i₁ i₁' R' R₀ b a₀` holds the chambers of a
  Levi subgroup \(M\) of \(G\) and of its centralizer, with ambient roots `R'`
  on the space `b`.
- `(RH, aH)` is a root set of the centralizer with Levi space `aH ⊇ b`, and
  `Hc : Finset E → aH` are its heights, which lie under the restricted heights
  of `C` at `g'` (`HeightsUnder`).
- For a face `Q` of `(R', b)`, `q Q ∈ b` is a point with
  `Q = posSet R' (q Q)`. The face of `(RH, aH)` is `posSet RH (q Q)`, the central
  space is \(z_Q\) = `centralSpace (leviRoots R' Q)`, and `ξ Q` is a transverse
  offset.
- For each Levi space `L` with `dDescent b z_Q aH L ≠ 0`, `J Q L` is a rational
  parabolic of `Y`, and `X Q L` is a `FaceChambers` datum. It identifies the
  chambers of `J Q L` with the chambers of the Levi roots of `posSet RH (q Q)`
  that contain the descent section \(S_L\) (`descentSection`).

## Definition

`Facet.descentFaceSum C RH aH q J g K l₀ s g'` is
\[
\sum_{Q \in \texttt{faces R' b}}
\texttt{descentFaceWeight (leviRoots RH (posSet RH (q Q))) b }z_Q\texttt{ aH (J Q) g}
\cdot \texttt{C.offsetFactor Q K l₀ s g'},
\]
that is, \(\sum_Q \bigl(\sum_L d_b(z_Q, \mathfrak a_H, L)\, v^{S_L}(g)\bigr)\,
\Phi_Q(g')\). The inner sum runs over `leviSpaces` of the Levi roots of
`posSet RH (q Q)`, and terms with vanishing coefficient are `0`.

## Theorems

- `Facet.restrictedWeight_eq_descentFaceWeight`. This is
  `restrictedWeight_eq_sum_faceWeight` for a face `Q` given together with a
  point `q ∈ b` and `hQq : posSet R' q = Q`. The proof substitutes `hQq`.
- `Facet.offsetFaceSum_eq_sum_descentFaceWeight`. Assume:
  - `R'` and `RH` are root sets with Levi spaces `b ≤ aH`;
  - the centralizer heights `Hc` lie under the restricted heights of `C` at
    `g'`, and both families are positive orthogonal sets after negation;
  - for every face `Q ∈ faces R' b`: `q Q ∈ b` with `posSet R' (q Q) = Q`;
    `z_Q ≤ centralSpace (leviRoots RH (posSet RH (q Q)))`; `ξ Q` is a
    transverse offset; and for every `L` with nonzero coefficient and every
    chamber `c` of `J Q L`, `Hc (posSet RH (q Q) ∪ S_c)` is the coordinate,
    under `X Q L`, of the height of the chart of `c` at `g`.

  Then `C.offsetFaceSum K l₀ s g' = descentFaceSum C RH aH q J g K l₀ s g'`.
  The proof rewrites each term of the face sum by
  `restrictedWeight_eq_descentFaceWeight`.
- `Facet.integral_weight_vertex_eq_sum_descentFaceWeight`. Assume
  `SplittingAtZeroStatement`, that `K` is open and compact, that the ambient
  heights at `ψ(g') s x` are positive for `x ∈ K`, and the hypotheses of the
  previous theorem. Then the integral over `K` (Haar measure
  `RationalLie.groupHaar B₁`) of `arthurWeight volume` at the vertex of
  `ψ(g') s x` equals `descentFaceSum C RH aH q J g K l₀ s g'`. The proof is
  `CentralizerChambers.integral_weight_vertex_eq_offsetFaceSum` followed by
  the previous theorem.

## Scope

- `SplittingAtZeroStatement` is a hypothesis of the integral theorem; this
  module does not prove it.
- The points `q Q`, the offsets `ξ Q`, the rational parabolics `J Q L`, the
  chamber data `X Q L`, the heights `Hc` and the compatibility `hX` are inputs.
  The module does not construct them.
- The factors `C.offsetFactor Q K l₀ s g'` are left as they are. The module
  `WeightFaceFactor` (`FacePair.offsetFactor_eq_offsetCharacter`) and the
  module `FacetFaceCharacter` rewrite them through the function \(\chi_Q\).
