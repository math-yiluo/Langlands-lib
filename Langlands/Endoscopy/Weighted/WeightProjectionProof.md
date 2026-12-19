# Proof of the projected orthogonal-set volume identity

`Langlands.Endoscopy.Weighted.WeightProjection.weightProjection` proves
[`WeightProjectionStatement`](WeightProjection.md), the Euclidean part of the
weight descent in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.3. The proof is a direct convex-geometric subdivision of the projected hull.
It uses no Fourier analysis.

Notation: \(R\) is a root set in a finite-dimensional real inner product space
\(E\), \(a\) a Levi space, \(z\subseteq b\subseteq a\) with \(z\) central,
\(V=b\cap z^\perp\) and \(\pi\) the orthogonal projection onto \(V\). For a
Levi flat \(L\subseteq a\) put \(W_L=a\cap L^\perp\). The map
\(f_L=\) `descentProjection b z a L` is \(\pi\) restricted to \(W_L\).
\((Y_S)\) is a positive orthogonal set indexed by the chambers \(S\) of \(a\).
\(D\) is the hull of the \(\pi(Y_S)\). For a Levi flat \(L\), \(C_L\) is the
hull of the \(\pi(Y_S)\) over the chambers \(S\supseteq Q_L\), where \(Q_L\) is
`descentSection R b z ξ L`.

## Existence of a transverse offset

`exists_transverseOffset` covers the first half of the statement. For each Levi
flat \(L\) with \(b+L\neq a\), the subspace \(b+L\) meets \(U=a\cap b^\perp\) in
a proper subspace of \(U\). Indeed \(a=b+(a\cap b^\perp)\), so \(U\subseteq b+L\)
would force \(b+L=a\). There are finitely many such \(L\), and a vector space
over an infinite field is not a finite union of proper subspaces
(`Submodule.exists_forall_notMem_of_forall_ne_top`). A point of \(U\) outside
all of them is a transverse offset.

## Chambers and the vertices that maximize a linear form

Here \(q\in a\), and `posSet R q` is the set of roots positive at \(q\).

- `exists_wall` and `crossing`: a chamber \(T\) other than the chamber of a
  regular point \(w\) has a simple wall with a root negative at \(w\). Crossing
  that wall (`exists_adjacentAlong`) strictly decreases the number of roots of
  \(T\) on the wrong side of \(w\).
- `gallery`: suppose \(q\) is nonnegative on the roots positive at \(w\). The
  proof inducts on the number of such roots outside \(T\). The defining
  property \(Y_T-Y_{T'}=r\,v\) with \(r\ge0\) of a positive orthogonal set,
  applied along the gallery, gives
  \(\langle q,Y_T\rangle\le\langle q,Y_{\mathrm{posSet}(w)}\rangle\). If equality
  holds and \(q\) is strictly positive on the crossed roots, then
  \(Y_T=Y_{\mathrm{posSet}(w)}\).
- `inner_le_of_posSet_subset`: every chamber \(S\supseteq\) `posSet R q`
  maximizes \(\langle q,Y_\cdot\rangle\).
- `exists_chamber_eq_of_isMax`: if \(Y_T\) maximizes \(\langle q,\cdot\rangle\),
  then \(Y_T=Y_S\) for some chamber \(S\supseteq\) `posSet R q`. The proof takes
  \(S\) to be the chamber of a small regular perturbation of \(q\) towards
  \(T\) (`exists_pos_perturbation`).
- `sub_mem_faceOrthogonal`: for chambers \(S,S'\supseteq\) `posSet R q`,
  \(Y_S-Y_{S'}\in a\cap(\text{faceSpace}(\mathrm{posSet}\,q))^\perp\). The proof
  applies the maximality at \(q\) and at \(q+t\,d\) for every \(d\) in the face
  space and small \(t>0\).

## Convex analysis

- `exists_mem_convexHull_argmax`: let \(v\) be an interior point of the hull of
  finitely many \(u_i\), and let \(c_i\) be real numbers. Then for some \(\eta\),
  \(v\) lies in the hull of those \(u_i\) at which \(c_i+\langle\eta,u_i\rangle\)
  is maximal. The function
  \(\eta\mapsto\max_i(c_i+\langle\eta,u_i-v\rangle)\) is continuous. It grows
  at least linearly in \(\|\eta\|\) because \(v\) is interior, so it attains a
  minimum. Suppose \(v\) were outside the hull of the active \(u_i\) at a
  minimizer. Then a separating functional (`geometric_hahn_banach_closed_point`)
  would give a direction of strict decrease.
- `inner_le_of_mem_convexHull` and `mem_convexHull_inter_of_le` pass a bound
  \(\langle p,\cdot\rangle\le M\) to hulls. A hull point at which the bound is
  attained lies in the hull of the points where it is attained.
- `convex_sub_mem`: translates of submodules are convex.

## Descent projections and volumes

- `descentProjection_injective`: if \(b+L=a\) and \(z\subseteq L\), then
  \(f_L\) is injective. A vector of \(W_L\) orthogonal to \(V\) is orthogonal
  to \(b\) and to \(L\), so it is zero.
- `dDescent_eq_normDet'`: when `dDescent b z a L` is nonzero it equals the
  norm-determinant of \(f_L\). The proof combines `dDescent_mul_gramVolume` for
  an orthonormal basis with `LinearMap.normDet_sq_eq_det_gram`.
- `volume_image_add_linearMap`: between spaces of equal dimension, the map
  \(w\mapsto t+f(w)\) multiplies volume by the norm-determinant of \(f\)
  (`LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`).
- `volume_sub_mem_eq_zero`: translates of proper subspaces are null.
- `projectedWeight_eq` rewrites `projectedWeight` as the real volume of the
  projected hull for any Borel measurable structure.

## Descent points of Levi flats

Let \(L\) be a Levi flat with `dDescent b z a L` nonzero. Then \(f_L\) is
bijective (`dDescent_ne_zero_iff`), so \(\dim W_L=\dim V\)
(`finrank_eq_of_dDescent_ne_zero`). `existsUnique_descentPoint` gives the
point \(p\in L\cap z^\perp\) with \(p-\xi\in V\), and
`descentSection_eq_posSet` identifies \(Q_L\) with `posSet R p`.
`faceSpace_posSet_eq_of_descent` shows that \(p\) is generic in \(L\): the
face space \(L'\) of `posSet R p` equals \(L\). Since
\(\xi=-(p-\xi)+p\in b+L'\), transversality gives \(b+L'=a\), so \(f_{L'}\) is
injective. Hence \(\dim W_{L'}\le\dim V=\dim W_L\), and \(W_L\subseteq W_{L'}\)
then forces \(L'=L\) (`eq_of_inf_orthogonal_eq`). `exists_descentPoint`
collects these facts.

## The pieces

- `piece_volume`: for \(L\) with `dDescent b z a L` nonzero, all \(Y_S\) with
  \(S\supseteq Q_L\) differ by vectors of \(W_L\) (`sub_mem_faceOrthogonal` at
  the descent point). So \(\pi(Y_S)=t+f_L(\mathrm{pr}_{W_L}Y_S)\) for a fixed
  \(t\in V\), and \(C_L\) is the image of the \(W_L\)-hull under an affine map
  with linear part \(f_L\). With `volume_image_add_linearMap` and
  `dDescent_eq_normDet'`,
  \(d_L\cdot\) `leviFaceWeight R a L Y` \(Q_L=\operatorname{vol}_V(C_L)\).
- `overlap_core` and `overlap_null`: let \(L\ne L'\) both have nonzero
  `dDescent`, with descent points \(p,p'\). Take a common point
  \(v=\pi(x)=\pi(x')\) of \(C_L\cap C_{L'}\), with \(x\) and \(x'\) in the
  corresponding hulls in \(a\). Then \(p-p'\in V\) and \(x-x'\perp V\). So
  \(\langle p-p',x-x'\rangle=0\), and both \(x\) and \(x'\) maximize both
  \(\langle p,\cdot\rangle\) and \(\langle p',\cdot\rangle\) over the hull of all
  \(Y_S\). With `exists_chamber_eq_of_isMax` and `sub_mem_faceOrthogonal`, \(x\)
  lies in \((Y_{S_0}+W_L)\cap(Y_{S_0'}+W_{L'})\). So \(C_L\cap C_{L'}\) lies in a
  translate of \(\pi(W_L\cap W_{L'})\). This subspace is proper: \(W_L\) and
  \(W_{L'}\) have the dimension of \(V\), and \(W_L\subseteq W_{L'}\) would give
  \(L=L'\). Hence the overlap is null.
- `covering`: take \(v\) in the interior of \(D\). Apply
  `exists_mem_convexHull_argmax` with \(u_S=\pi(Y_S)\) and
  \(c_S=\langle\xi,Y_S\rangle\). This gives \(\eta\in V\) such that \(v\) is in
  the hull of the \(\pi(Y_S)\) for the \(S\) maximizing \(\langle q,Y_S\rangle\),
  where \(q=\xi+\eta\). Let \(L\) be the face space of `posSet R q`. Then
  \(\xi=-\eta+q\in b+L\), so \(b+L=a\) and \(f_L\) is injective. Two cases
  remain.
  - If \(\pi(W_L)=V\), then \(f_L\) is bijective and `dDescent b z a L` is
    nonzero. The point \(q\in L\cap z^\perp\) has \(q-\xi=\eta\in V\), so
    \(Q_L\) is `posSet R q`, and \(v\in C_L\).
  - Otherwise \(v\) lies in a translate of the proper subspace \(\pi(W_L)\).

## The identity

`weightProjection` takes `borel E` as the measurable structure. It drops the
terms with zero `dDescent` (`Finset.sum_filter_of_ne`) and rewrites each
remaining term with `piece_volume`. It then shows
\(\operatorname{vol}(D)=\sum_L\operatorname{vol}(C_L)\), where \(L\) runs over
the Levi flats with nonzero `dDescent`:

- Each \(C_L\) is contained in \(D\).
- \(D\) is contained in the union of the \(C_L\), the frontier of \(D\) and
  finitely many translates of proper subspaces (`covering`). The frontier of a
  convex set is null (`Convex.addHaar_frontier`).
- The \(C_L\) are compact and pairwise almost disjoint (`overlap_null`), so
  `measure_biUnion_finset₀` gives the measure of their union.

All volumes are finite, so the identity passes to real volumes.
