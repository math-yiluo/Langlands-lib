# Weights of a centralizer below a twisted Levi space

This file gives the Euclidean core of the lemma in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.3 ("Formule de
descente du poids"), pp. 142–144. Let
\(\eta\in\tilde K_M\cap\tilde M(F)_{p'}\) and let \(G=G_\eta\),
\(M=M_\eta\) be the connected centralizers. Waldspurger fixes a Levi subgroup \(R\) of \(G\) with
\(T^*\subset R\subset M\) and the natural inclusion
\(\mathfrak a_{\tilde M}\subset\mathfrak a_R\). For a twisted parabolic
\((P,\tilde P)\in\mathcal P(\tilde M)\) with \(P_\eta=P\cap G\) and a
parabolic \(S\in\mathcal P^{G}(R)\) with \(S\subset P_\eta\), the proof on
p. 144 writes \(x=muk\) and finds that \(H_{\tilde P}(x)\) is the
orthogonal projection of \(H_S(x)\) to \(\mathfrak a_{\tilde M}\),
independently of the choice of \(S\). It then applies Arthur's descent
formula for \((G,M)\)-families. The Lean statements here follow a
different route: they compare volumes of convex hulls.

## Setting

Everything lives in one finite-dimensional real inner product space
\(E\). The twisted data are a root set `R'` with a Levi space `b` (the
space \(\mathfrak a_{\tilde M}\)). The centralizer data are a root set
`R` with a Levi space `a` (the space \(\mathfrak a_R\) of the Levi
subgroup \(R\) of \(G_\eta\)). The hypothesis `b ≤ a` is the inclusion
\(\mathfrak a_{\tilde M}\subset\mathfrak a_R\). Chambers are root sets
`posSet R h` at regular points (`GMFamily.parabolics`). Heights are
families `H' : Finset E → b` and `H : Finset E → a`.

`HeightsUnder R' R b a H' H` is the Euclidean form of the identity on
p. 144. Take a point `h` of `b` that is regular for `R'` (the generic
\(x^*\) of §4.3, defining \(\tilde P\)). The roots of `R` positive at `h`
are those of the unipotent radical of \(P_\eta\). A chamber `S` of `a`
contains them exactly when \(S\subset P_\eta\). For every such `S` the
definition requires
\[
  H'_{\tilde P}=\operatorname{pr}_b H_S,\qquad \tilde P=\texttt{posSet R' h}.
\]

## The hull identity

Write \(V=b\cap(\mathfrak a_{\tilde G})^\perp\) for
`relativeSpace R' b`. Assume that the negative centralizer heights
\(-H\) form a positive orthogonal set
(`GMFamily.IsPositiveOrthogonalSet`).

- `inner_le_of_posSet_subset` is a support lemma. Let `S'` be a chamber
  of `a` containing every root positive at a point `h` of `a`. Then
  \(\langle h,Y_S\rangle\le\langle h,Y_{S'}\rangle\) for every chamber
  `S`. The proof is an induction on the size of `S \ S'`. Cross a wall
  of `S` whose simple root is negative on `S'`; positivity across this
  wall and \(\langle\alpha,h\rangle\le0\) for its root \(\alpha\notin S'\)
  give the inequality.
- `convexHull_projected_eq_of_heightsUnder` shows that, after projection
  to \(V\), the negative twisted heights and the negative centralizer
  heights have the same convex hull. Each twisted vertex is a centralizer
  vertex, because every point of `a` lies in the closure of a chamber
  (`exists_parabolic_posSet_subset`). Not every centralizer chamber lies
  under a twisted chamber. Suppose some centralizer vertex were outside
  the hull. Strictly separate it by a linear form and move the form to a
  regular point `w` of \(V\) (`dense_regular_relativeSpace`). The support
  lemma at `w` then gives a contradiction.
- `twistedWeight_eq_projectedWeight_of_heightsUnder` is the restriction
  theorem. Assume the twisted heights are positive orthogonal too and
  that `HeightsUnder` holds. Then the twisted weight `twistedWeight R' b H'`
  is the Euclidean volume in \(V\) of the hull of the projections of the
  negative centralizer heights, as a complex number.

## The face identity

For a face `Q` of `a` (a parabolic \(Q\supset R\) with Levi component
\(L\)), `faceSpace_eq_centralSpace` identifies \(\mathfrak a_L\) with the
common kernel of the Levi roots `leviRoots R Q`. A chamber `S` with
`Q ⊆ S` (that is, \(S\subset Q\)) is `Q ∪ S_L` for a unique chamber
\(S_L\) of the Levi component, which is Waldspurger's map
\(S_L\mapsto S\) defining \(c^Q_R\) on p. 143.
`faceWeight_eq_projectedWeight` says that the projected weight over the
chambers containing `Q`, in \(a\cap\mathfrak a_L^\perp\), is the
projected weight of the Levi family \(S_L\mapsto Y_{Q\cup S_L}\).
`isPositiveOrthogonalSet_face` restricts positivity to that family.
`faceWeight_eq_twistedWeight` identifies the first projected weight of
the negative heights with `twistedWeight (leviRoots R Q) a`, the regular
limit for the Levi component. This is the Euclidean form of the weight
\(v^Q_R\).

## Hypotheses

The restriction theorem and the face identity take
`WeightHullStatement` (module `Langlands.Endoscopy.Weighted.WeightHull`)
as a hypothesis `hW`. It identifies a regular limit of chamber sums with
the volume of a projected hull. This file does not prove it.
`projectedWeight_congr` and `projectedWeight_congr_range` say that a
projected weight depends only on the projected hull and on the set of
points, respectively.
