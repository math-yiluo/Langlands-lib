# Reducing the cell covering to normalizer representatives

The module derives `Facet.CellCoveringStatement` (module `FacetCellCovering`)
from two statements about rational points normalizing a maximal split torus:

- `Facet.NormalizerDecompositionStatement`: every parabolic cell
  \(Q(F)\,g\,G_v\) contains a point of the normalizer lying in the special
  compact \(K_0\);
- `Facet.NormalizerCarryingStatement`: such a point can be changed on the right
  by an element of \(G_v\) into a point of \(K_0\) that carries \(v\) to an
  admissible fixed position in the chart and in the enclosing chart.

The theorem `cellCovering_of_normalizer` proves the implication. The module
states the two statements and does not prove them. On the way it proves two
general facts: a rational point carrying one fixed position to another is a
graded motion, and finitely many cells suffice as soon as every point lies in
some cell of the required kind.

Throughout, \(K_0\) is `Y.base.model.integralPoints`, the integral points of
the base model; by `Chart.Base.points` these are the points fixing \(v_0\).
\(G_v\) is the full fixer `U.compact.K` of \(v\) (`Inherited.At.full`).

## Carrying gives graded motions

Let `hg : C.Carries v w g` for a chart `C`, rational coordinates `f` and
fixed positions \(v\), \(w\) of a transport `t`.

By [FacetCarryingLattices](FacetCarryingLattices.md), `hg.smul_mem_lattice_iff`
and `hg.smul_mem_strict_iff` identify the lattices and the strict lattices
at these two positions, depth by depth.

- `Chart.Carries.latticeEquiv` is the additive isomorphism \(X\mapsto gX\) of
  the lattices of depth \(d\) at \(v\) and \(w\), with inverse
  \(Y\mapsto g^{-1}Y\). It maps the strict lattice onto the strict lattice,
  so it induces `Chart.Carries.gradeQuotientEquiv` between the quotients
  `f.GradeQuotient v d` and `f.GradeQuotient w d`.
- `Chart.Carries.gradeMap hg hc hv hw f d` composes this isomorphism with the
  identifications `Chart.Realizes.gradeEquiv` of both quotients with the
  common grades, for a realized chart `hc : C.Realizes t`.
- `Chart.Carries.gradedMotion`: `hg` together with these grade maps is a
  `Chart.GradedMotion f v w g`. The leading coefficient of \(gX\) at \(w\) is
  the image of the leading coefficient of \(X\) at \(v\), because
  `gradeEquiv` sends the class of a lattice vector to its leading
  coefficient.

## Finitely many cells

For a parabolic `J : Y.Parabolic T q` and a full fixer `U : Y.At Z`:

- `Inherited.Parabolic.map_mem_leviRadical`: every rational point of the
  parabolic \(Q\) lies in `J.leviRadical`, the products of a rational Levi
  point and a rational radical point. The rational Levi
  `J.Q.levi` has a unipotent radical with a retraction
  \(\rho : Q\to L\) whose kernel on points is that radical
  (`IsRationalLeviSubgroup.exists_unipotentRadical_retraction`). For a
  rational point \(z\) of \(Q\), the point \(l(\rho(z))^{-1}z\) lies in the
  kernel of \(\rho\). Two unipotent radicals have the same image
  (`IsUnipotentRadical.range_eq`), so this point comes from a rational point
  \(b\) of `J.U`, and \(z = l(\rho(z))\,u(b)\).
- `Inherited.Parabolic.mul_mem_cell`: cells are stable under left
  multiplication by `J.leviRadical`.
- `Inherited.Parabolic.isOpen_cell`: each cell is open for the topology of
  rational points, as the union over \(p\) in `J.leviRadical` of the
  translates \(p\,n\,G_v\) of the open subgroup \(G_v\)
  (`Compact.isOpen`); left multiplication is continuous
  (`rationalPoint_isTopologicalGroup`).
- `Inherited.Parabolic.exists_finite_cells`: let \(\Phi\) be a property of
  rational points such that every \(g\) lies in the cell of some \(n\) with
  \(\Phi(n)\). Then there are finitely many points \(n_1,\dots,n_b\) with
  \(\Phi(n_j)\) whose cells cover \(G(F)\). The cells of the chosen points
  \(n_g\), \(g\in K_0\), are an open cover of \(K_0\), which is compact
  (`IntegralModel.isCompact_integralPoints_localField`); take a finite
  subcover. A point \(g\in G(F)\) is \(zc\) with \(z\in Q(F)\) and
  \(c\in K_0\) (`LocalParabolic.covering` for `J.Q`). Then \(c\) lies in one of
  the finitely many cells, and so does \(g\) by the two previous facts.

## The two statements

Both statements carry the hypotheses of `Facet.CellCoveringStatement` and
concern a commutative group scheme \(H\), affine over the base, and a
morphism `a : H.toGrp ⟶ Y.C.G` that is a maximal split torus
(`IsMaximalSplitTorus a`) whose geometric points lie in the chart torus.
These are the first two clauses of `Chart.Special`. Write
\(N\) for the normalizer of the subgroup of rational points of the torus in
the rational points of `Y.C.G`.

`Facet.NormalizerDecompositionStatement` concerns one chart, a parabolic `J`
and a full fixer `U` of \(v\). It also assumes the third clause of
`Chart.Special` at \(v_0\): every element of \(N\) acts on the rational points
of the torus as an element of `Y.C.reflectionGroup v₀` fixing \(v_0\). The
conclusion: every rational point \(g\) lies in `J.cell U n` for some
\(n\in N\cap K_0\).

`Facet.NormalizerCarryingStatement` concerns the chart and the enclosing
chart, full fixers `U`, `U₀` and an inclusion `i : U.Inclusion U₀`. For every
\(n\in N\cap K_0\) it asks for a rational point \(n'\) and a position \(w'\)
such that

- \(n^{-1}n'\in G_v\) and \(n'\in K_0\);
- \(w'\) is fixed for `t` and for `t₀`, and every admissible depth for
  \((t,v)\) is admissible for \((t,w')\);
- `Y.C.Carries v w' n'` and `Y₀.C.Carries v w' (rationalPoints.map i.j n')`.

## The reduction

`cellCovering_of_normalizer` takes the two statements. The base
`Y.base : Y.C.Base v₀` contains `Chart.Special v₀`, which supplies a torus
with all three clauses. For \(g\in G(F)\), the decomposition statement gives
\(n\in N\cap K_0\) with \(g\in\) `J.cell U n`, and the carrying statement gives
\(n'\) and \(w'\). Since \(n^{-1}n'\in G_v\), \(n'\) lies in the cell of \(n\),
so the two cells coincide (`Inherited.Parabolic.cell_eq_of_mem`) and contain
\(g\). The cell target has target \(w'\), its two position conditions, the
admissibility condition, and the grade maps `Chart.Carries.gradeMap` for the
two carrying conditions, the charts being realized (`Inherited.realizes`).
By `Chart.Carries.gradedMotion`, \(n'\) realizes this target through `i`
(`CellTarget.Realizes`). Then `exists_finite_cells`, with the property of
realizing some cell target, gives finitely many cell targets and
realizations whose cells cover \(G(F)\).

## Relation to the source

The decomposition statement is the existence half of the classical bijection
\(N^L_{d,F}\backslash N_{d,F}/(N_{d,F}\cap G_{d,v})\simeq
Q_d\backslash G_d/G_{d,v}\), quoted as well known in the proof of Lemma 3.11
of Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), p. 1775. Bruhat and Tits,
*Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972),
Proposition 7.4.15 (p. 174), identifies the double cosets
\(P_\Omega\backslash G/P_{\Omega'}\) with \(W_\Omega\backslash W/W_{\Omega'}\).
It gives \(G=Q(F)\,N(F)\,G_v\). The statement also places the representative
in \(K_0\). This uses the normalizer clause of `Chart.Special`: an element of
\(N\) is the product of a point centralizing the torus, which lies in the
Levi, and an element of the reflection subgroup fixing \(v_0\).

The carrying statement records the properties of Waldspurger's
representatives \(n_F\) (§3.9, pp. 1773–1774) used in Lemma 3.11. They are
integral, they move \(v\) to \(n_R(v)\) compatibly with the actions on the
apartment, and in §5.3 they act on both the Levi \(L_d\) and \(G_d\). The
admissibility of the target and the enclosing chart condition are the
conditions of `CellTarget` in module `FacetNormalizerCells`.

The finiteness argument and the passage from carrying to graded motions
are internal deductions from the Library results named above.
