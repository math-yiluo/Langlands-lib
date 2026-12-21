# Chambers of a Levi subgroup and of its centralizer

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.8, associates
with a parabolic subgroup \(P\in\mathcal P(M)\) of the ambient group \(G\) the
parabolic subgroup \(P'=P\cap G'\in\mathcal P^{G'}(M')\) of a subgroup \(G'\)
with Levi subgroup \(M'\subseteq M\) (in §6.9, \(G'\) is the centralizer of the
leading toral element and \(M'=M\cap G'\)). For a point \(g'\) of \(G'\) and a
point \(y\) of \(G\), the proof of Proposition 6.9 on p. 1807 writes the height
\(H_P(\psi(g')y)\) as \(\psi(H'_{P'}(g'))_M\) plus a height difference, and
decomposes the weight \(v^G_M(\psi(g')y)\) accordingly. This module records the
association \(P\mapsto P'\) for the rational parabolics of
`Langlands.Endoscopy.Weighted.LocalVertices`, in the Euclidean coordinates of
`Langlands.LinearAlgebra.GMFamilies`, and proves the decomposition of the
weight of the local vertices at \(\psi(g')y\).

## The structure

`CentralizerChambers B B' ψ i i' R' R b a` takes integral models `B` of `G`
and `B'` of `G'`, a homomorphism `ψ : G' ⟶ G`, Levi embeddings `i : M ⟶ G`
and `i' : M' ⟶ G'`, root sets `R'` and `R` in a Euclidean space `E`, and
subspaces `b` and `a` of `E` (\(\mathfrak a_M\) and \(\mathfrak a_{M'}\)). Its
fields are:

- `ambient : LocalParabolics B i` and `centralizer : LocalParabolics B' i'`,
  the rational parabolics of `G` with Levi `M` and of `G'` with Levi `M'`;
- `levi : M' ⟶ M`;
- `coord` and `coord'`, linear maps from the real functionals on rational
  characters of `M` and of `M'` (the values of `LocalParabolic.height`) to `b`
  and to `a`;
- `restrict`: for every functional `φ` on the rational characters of `M'`,
  `coord (φ ∘ characterRestrict levi)` is the orthogonal projection of
  `coord' φ` onto `b`;
- `chamber` and `chamber'`, bijections from the indices of `ambient` and of
  `centralizer` to the chambers `parabolics R' b` and `parabolics R a`;
- `partner`, sending each ambient index to a centralizer index, with a
  morphism `parabolic x` from the partner parabolic to the ambient parabolic
  that is compatible with the Levi factors (`map_levi`) and covers `ψ`
  (`map_parabolic`);
- `face`: the chamber of the partner of `x` is `centralizerFace R (chamber x)`,
  the roots of `R` in the chamber of `x`. This is the Euclidean form of
  \(P'=P\cap G'\).

`pair x` is the `ParabolicPair` of `Langlands.Endoscopy.Weighted.LeadingHeight`
formed by the ambient parabolic of `x` and its partner.

## Heights in coordinates

Each height family is indexed by finite sets of roots and is zero off the
chambers.

- `ambientHeight g P` is `coord` of the height of `g ∈ G(F)` for the ambient
  parabolic of the chamber `P` of `(R', b)`.
- `centralizerHeight g' S` is `coord'` of the height of `g' ∈ G'(F)` for the
  centralizer parabolic of the chamber `S` of `(R, a)`.
- `restrictedHeight g' P` is `coord` of the height of `g'` for the partner of
  `P`, composed with restriction of characters from `M` to `M'`.
- `differenceHeight g' y P` is `coord` of
  `(pair x).heightDifference g' y` for the index `x` of `P`, the height of
  \(\psi(g')y\) for `P` minus the restricted height of `g'` for the partner.

`vertexMap` composes `coord` with the orthogonal projection of `E` onto
`relativeSpace R' b` (\(\mathfrak a_M^G\)). The vertices
`ambient.vertex vertexMap g` are the projected negative heights of
`LocalParabolics.vertex`.

## Results

- `eq_of_subset_of_mem_parabolics`: for a root set `R`, a chamber of `(R, a)`
  contained in a chamber is equal to it.
- `IsOrthogonalHeights.sub`: the difference of two orthogonal sets is
  orthogonal.
- `ambientHeight_map_mul`: `ambientHeight (ψ(g') * y)` is
  `restrictedHeight g' + differenceHeight g' y`. This follows from the
  definition of `heightDifference`.
- `heightsUnder`: for a root set `R ⊆ R'`, `HeightsUnder R' R b a
  (restrictedHeight g') (centralizerHeight g')`. At a regular point `h` of
  `b`, the field `face` and `centralizerFace_posSet` show that the partner
  chamber of `posSet R' h` is `posSet R h`. A chamber of `(R, a)` containing it
  equals it, so the two heights correspond through `restrict`.
- `weight_vertex`: if the negative ambient heights at `g` form a positive
  orthogonal set, the volume of the hull of `ambient.vertex vertexMap g`
  (`arthurWeight` for the volume of `relativeSpace R' b`) equals
  `twistedWeight R' b (ambientHeight g)`. The proof reindexes the vertices by
  `chamber` and applies `weightHull`.
- `weight_vertex_map_mul` (**decomposition of the weight**, p. 1807): assume
  formula 4.7(4) (`SplittingAtZeroStatement`), root sets `R ⊆ R'` with Levi
  spaces `b ≤ a`, and transverse offsets `ξ` as in `splitDescentWeight`. Assume
  that the negatives of `ambientHeight (ψ(g') * y)`, of `restrictedHeight g'`
  and of `centralizerHeight g'` are positive orthogonal sets. Then the
  `arthurWeight` of `ambient.vertex vertexMap (ψ(g') * y)` equals
  `splitDescentWeight R' R b a ξ (centralizerHeight g') (differenceHeight g' y)`,
  that is,
  \[
    v^G_M(\psi(g')y)=\sum_{Q\in\mathcal F(M)}\ \sum_{S'}
      d^Q_{M'}(M,S')\,v^{S'}_{M'}(g')\,u_Q(K_Q).
  \]
  The family `differenceHeight g' y` is orthogonal as the difference of the two
  orthogonal families `ambientHeight (ψ(g') * y)` and `restrictedHeight g'`.
  The proof combines `weight_vertex`, `ambientHeight_map_mul`, `heightsUnder`
  and `twistedWeight_add_eq_splitDescentWeight` of
  `Langlands.Endoscopy.Weighted.WeightSplitDescent`. The weight hull and
  weight projection statements enter through their Library proofs `weightHull`
  and `WeightProjection.weightProjection`.

## Scope

The structure does not relate the bijections `chamber` and `chamber'` to the
roots of the parabolic subgroups. The positivity of the three height families
is therefore a hypothesis of `weight_vertex_map_mul`. For the ambient and the
centralizer heights this is the positivity of the negative heights of a point
(Arthur's \((G,M)\)-orthogonal sets). For `restrictedHeight` it is the same
property of the centralizer heights restricted to `M`. None of these is proved
here. Formula 4.7(4) is a hypothesis, as in `WeightSplitDescent`.

On a left quotient by a subgroup of the Levi, `LocalParabolics.weight_vertices`
identifies the `arthurWeight` of `ambient.vertices vertexMap` at the class of a
point with that of `ambient.vertex vertexMap` at the point. So
`weight_vertex_map_mul` also computes the weight of the vertices at the class
of \(\psi(g')y\).
