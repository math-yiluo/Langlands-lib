# The two central summands of the diagram

`DiagramCentersStatement` states the splitting on cocharacters and its
extension to a characteristic-zero field. It is the linear algebra of
the isogeny chain and (1) in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.3, p. 151. The comparison of the rational summands
comes from *L'endoscopie tordue n'est pas si tordue, intégrales orbitales*,
manuscript §3.6, pp. 33–34, lemma (i).

The notation `D D' E A B` is that of `DiagramRootScale`. In
`DiagramAmbient P H G`, the last two data are for \(\bar H,\bar G\).
The maps on cocharacters have the following meanings.

* \(g\) identifies the torus of \(\bar G\) with the connected fixed
  torus. The inclusion \(e\) from its simply connected cover has image
  the integral coroot lattice. Its composite with \(g\) is \(f\).
* \(h\) identifies the maximal torus of \(\bar H\) with the torus of
  \(\bar G_{\rm SC}\) by \(\bar\xi^{-1}\) in §5.3. The maps
  \(e_1\) and \(h^{-1}e_2\) have images the coroot lattices of
  \(M'_\epsilon\) and \(\bar H\).
* `first` and `barred` give the root formulas on the full tori.
  `second` identifies each root of \(\bar H\) with the restriction
  of the indicated root of \(\bar G\) via \(eh\). Only roots involved
  in the matching are indexed on \(\bar G\).

Write \(Z_C(k)\) here for \(k\) tensored over \(\mathbb Z\) with
`CentralProjection.centralLattice C`, the common kernel of the roots.
The two coordinate maps are

\[
 (x,y)\longmapsto e_1 x+y,\qquad
 (x',(u,v))\longmapsto ee_2x'+eh u+v .
\]

The statement asserts bijectivity of both maps and gives the unique
pair of linear equivalences \(s,z\) with the indicated comparison
and coroot formulas. In particular

\[
 z:Z_{M'_\epsilon}(k)\simeq Z_{\bar H}(k)\oplus Z_{\bar G}(k),\qquad
 \pi g(ee_2s(x)+eh u+v)=e_1x+y \quad ((u,v)=z(y)).
\]

The inverse of `DiagramTorus` thus sends \(e_1x+y\) to the image
under \(g\) of the second coordinate expression. The coroot formula
specifies the same restriction as `IsDiagramIsogeny.push` over
\(\mathbb Q\). The root formulas explain the central splitting.
On a fixed cocharacter each orbit sum evaluates to its length times
the evaluation of one root, so the pullback of the first root is
\(k_i\) times the indicated barred root. The nonzero multipliers
allow the common kernels to be compared in characteristic zero.
Galois equivariance, the identification with Lie algebras of group
schemes and the realization of the input root formulas are separate
questions.
