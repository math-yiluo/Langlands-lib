# Comparing mixed forms by ordinary projections

This criterion combines the p-adic support and germ arguments of
`GermCentreRecovery` and `GermCentreRows` with real comparison as in
`KOrbitalProduct`. It is a derived step toward the compound comparison
in Arthur, *A stable trace formula I. General expansions*, §6, pp. 86–87.
Its local models are the passages from regular to singular evaluations in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.7.4, pp. 401–405, and V.1.11, pp. 489–490, in particular the two
pairs of local representation conditions in V.1.11, (1)–(4).

For each of finitely many nonarchimedean local fields of characteristic
zero, indexed by \(w\in W\), take a source Levi \(M_w\) in \(X_w\).
Suppose each ambient space admits a `LocalTriplet`. Let \(Z_w\) be a
`GermCentreCover` on \(M_w\). Thus every nonempty semisimple fibre of one
stable class parameter occurs as the fibre of a centre in \(Z_w\). Write
\(D_w\) for `sourceGeom` on \(M_w\). For a centre \(a_w\) let \(N_w\)
be `regularNear` for its parameter and let \(g_w\) be its ordinary Shalika
projection. The image of \(g_w\) lies in the space of distributions over
that centre.

For a finite set \(V\) of real places take induced Levi spaces and their
orbital data with finite geometric outer order on each supported ambient
component and `kEquiCharts` at every equisingular class. Use the spaces
\(E_v\) of equisingular geometric distributions tensored with the dual
Haar line as in `KOrbitalProduct`.

Let \(H,G\) be multilinear forms on these two families of spaces. Whenever
the finite-place inputs belong to the respective spaces over a tuple of
centres, require each one-variable real slice of both forms to satisfy
`kEquiLocal`. Then `MixedGermCentresStatement` asserts the equivalence
of the following conditions.

* \(H=G\) on the entire product.
* For every tuple \(y\) of `kMeasuredRegular` inputs and every tuple of
  centres \(a\), on a neighborhood in \(\prod_w N_w\), whenever every
  index \(i_w\) is ambient regular, one has
  \[
   H((g_w(\mathrm{ev}_{i_w}))_w,y)=G((g_w(\mathrm{ev}_{i_w}))_w,y).
  \]

The neighborhood can depend on \(a,y\). The comparison here tests the
**projected** orbital evaluations. Applying it starting from identities
on the original regular rows requires control of the diagonal terms of
the two forms. This statement gives neither those weighted identities
nor the existence of the covers and local presentations.
