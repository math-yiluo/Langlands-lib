# Grade isomorphisms induced by lattice-matching maps

Module `Langlands.Endoscopy.Weighted.FacetGradeEquiv`.

Let `C` and `C'` be charts over the same tame grading, with coordinates
`f : C.Coordinates` and `f' : C'.Coordinates`, and let `v`, `w` be rational
toral points. The module shows that a map of rational Lie algebras that
matches the depth lattices $\mathfrak g_{v,d}$ of `f` with the lattices
$\mathfrak g'_{w,d}$ of `f'` in every depth $d$ induces an additive
isomorphism of the leading-term grades in every depth. It then applies this to
a rational move into a conjugate chart (`Chart.CarriesTo`).

## Lattice-matching maps

The hypothesis is, for a map $\varphi$ of rational Lie algebras,
$$
  \forall d\;\forall X,\qquad \varphi(X)\in\mathfrak g'_{w,d}\iff X\in\mathfrak g_{v,d}.
$$

* `Chart.Coordinates.strict_iff_of_lattice_iff`: the same equivalence then
  holds for the strict lattices $\mathfrak g_{v,d+}$ and $\mathfrak g'_{w,d+}$.
  An element of a strict lattice lies in a lattice of some larger depth
  $d+\delta$ with $\delta>0$ (`Chart.Coordinates.exists_lattice_of_mem_strict`),
  and the lattice of depth $d+\delta$ lies in the strict lattice of depth $d$
  (`Chart.Coordinates.lattice_add_le_strict`). Apply the hypothesis at depth
  $d+\delta$ in each direction. Here $\varphi$ is any function.
* `Chart.Coordinates.latticeEquivOfLatticeIff`: for an additive equivalence
  $\varphi$, the restriction
  $\mathfrak g_{v,d}\simeq\mathfrak g'_{w,d}$, with inverse the restriction of
  $\varphi^{-1}$.
* `Chart.Coordinates.map_strict_of_lattice_iff`: this restriction carries the
  strict sublattice onto the strict sublattice.
* `Chart.Coordinates.gradeEquivOfLatticeIff`: given that the leading maps of
  `f` and `f'` have ranges `t.grade v d` and `s.grade w d`, the composite
  $$
   \texttt{t.grade v d}\;\simeq\;\mathfrak g_{v,d}/\mathfrak g_{v,d+}
   \;\simeq\;\mathfrak g'_{w,d}/\mathfrak g'_{w,d+}\;\simeq\;\texttt{s.grade w d}
  $$
  of the inverse of `Chart.Coordinates.quotient`, the quotient map
  `QuotientAddGroup.congr` of the lattice equivalence and
  `Chart.Coordinates.quotient`.
* `Chart.Coordinates.leading_of_lattice_iff`: if the leading term of
  $X\in\mathfrak g_{v,d}$ is $a$, then the leading term of $\varphi(X)$ is the
  image of $a$. The leading term of $X$ is the reduction of $X$, which the
  inverse of `quotient` sends to the class of $X$; the rest is definitional.
* `Chart.Coordinates.exists_gradeEquiv_of_lattice_iff`: if `C` realizes `t`,
  `C'` realizes `s`, `t.Position v` and `s.Position w`, then there is a family
  of additive isomorphisms `t.grade v d ≃+ s.grade w d`, one for every depth,
  with the property of `leading_of_lattice_iff`. The range hypotheses come from
  `Langlands.Endoscopy.Weighted.Facet.descent`.

## Moves into a conjugate chart

* `Chart.geometricAdjoint_mul_inv`: the geometric adjoint action of a rational
  point after that of its inverse is the identity.
* `Chart.CarriesTo.inv_smul_mem_lattice_iff`: if `C.CarriesTo g v w n`, then
  for coordinates `f` of `C` and `f'` of `C.rechart g`,
  $$
   n^{-1}\cdot X\in\mathfrak g_{v,d}\iff X\in\mathfrak g'_{w,d}.
  $$
  Both memberships are split bounds of the geometric extension
  (`Chart.Coordinates.splitBound_iff`). The extension of $n^{-1}\cdot X$ is the
  geometric adjoint image of the extension of $X$ (`Chart.extend_smul`), and
  the `bounds` field of `CarriesTo`, applied to that image, gives the
  equivalence after `geometricAdjoint_mul_inv`.
* `Chart.rechartInvAdjoint`: the additive equivalence $X\mapsto n^{-1}\cdot X$
  from the rational Lie algebra of `C.rechart g` to that of `C`. The two charts
  have the same group `C.G`.
* `Chart.CarriesTo.exists_gradeEmbedding`: if `C` realizes `t`,
  `C.rechart g` realizes `s`, `t.Position v`, `s.Position w` and
  `C.CarriesTo g v w n`, then there are additive isomorphisms
  `s.grade w d ≃+ t.grade v d`, one for every depth, for which `n` is a
  `GradeEmbedding f f' (𝟙 C.G) n` in every depth. This is
  `exists_gradeEquiv_of_lattice_iff` for `rechartInvAdjoint`, after the
  identity `Lie.targetMapLinear (𝟙 C.G) F Y = Y`.

## Origin

These are the formal parts of the comparison of grades in Waldspurger,
*Endoscopie et changement de caractéristique* (preprint), §5.1, Lemme 5.1: a
rational element that matches the Moy–Prasad filtrations at two points
induces isomorphisms of the successive quotients, and its action on leading
terms is the induced one. The range of the leading maps is
`DescentStatement`, proved by `descent`.
