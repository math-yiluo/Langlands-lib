# Hecke tests on the central height domain

`GeometricTests.hecke` gives the test space for the finite-place cuts in
Arthur's geometric comparison. The source for the space $\mathcal H(G,S,\zeta)$
and the archimedean compact subgroup is James Arthur, *A stable trace formula I.
General expansions*, §1, pp. 13–14. The central translations occur in
*A stable trace formula III. Proof of the main theorems*, §2, pp. 15–16.
The construction concerns the vector space of tests. It does not choose
Haar measures or define a convolution product.

## Coordinates and support

Take $S$ containing the archimedean places, central data $(Z,\zeta)$ and
the inclusions of $Z_S$ in the height domains of the components. Use the
height domain $G_S^Z$ of `HeightDomain`, with its disjoint union topology.
The functions transform on the left by $\zeta_S^{-1}$. In `CompactSupportMod`
the closure of the nonzero locus in the domain is contained in the $Z_S$
translates of a compact set. Taking its image under `forgetHeight` gives
`hecke_compactModTorus`.

`SmoothOnDomain` uses local smooth extension in archimedean coordinates.
At each point of each component the function agrees on a neighbourhood
with a smooth real function of finitely many complex variables evaluated
at entries of algebraic representations at infinity. `ArchEntry` allows a
left translate in each entry. The completion at a real or complex place
is mapped into $\mathbb C$ by its embedding. A neighbourhood here is taken
in the full component of the height domain, so the expression is locally
independent of the finite coordinates.

This describes smoothness in ambient matrix coordinates on the height
slice. For the usual smooth interpretation, a faithful closed matrix
embedding gives ambient coordinates, and the height condition at fixed
finite coordinates cuts out a translate of a closed Lie subgroup. Local
smooth functions on an embedded submanifold extend in a chart, and a
bump function gives a smooth extension on the ambient vector space near
the chosen point. Conversely all the translated matrix entries are smooth
in the archimedean variables. These facts explain the coordinate choice.
The Lean definition uses the local extension criterion directly. It does
not prove a comparison with a separately constructed manifold atlas.

For addition the proof combines the two finite lists of coordinates by a
disjoint sum, composes the two smooth functions with the projections and
adds. The bound on support uses the union of the two compact sets.

## Compact types and operations

`ArchCompact` specifies on each component a maximal compact subgroup among
subgroups supported at infinity. `ArchCompact.FiniteType` asks that, as $x$
varies on that component, the functions $(k,l)\mapsto f(kxl)$ lie in one
finite-dimensional space. `ArchCompact.finiteType_iff` identifies this with
a finite-dimensional bound on all the two-sided translates of the function
on the component. The proof applies `TraceFormula.Ordinary.Arch.finiteRows`
to the two orders of the variables. The compact type space for a sum is
bounded by the sum of the two spaces.

* `hecke_finiteCut` multiplies a test by the indicator of a componentwise
  clopen set at a finite place in $S$, invariant under the local central
  torus. Equivariance is preserved. Locally the result agrees either with
  the original test or with zero. The support can only shrink. The two
  compact variables act trivially at this place, so the original bound on
  compact types still works.
* `hecke_translationInvariant` deals with a rational central element bounded
  outside $S$. Its image lies in every component's height domain by
  `GlobalCentre.atIndices_mem_domain`. Translation is continuous on each
  component and on the disjoint union. Translate the compact bound by the
  inverse element, and change the origins in the archimedean entries.
  Centrality preserves the character law and lets the translation pass
  through the compact variables without changing the compact type bound.

The compact subgroups and central inclusions are parameters. The argument
uses no independence of distributions and imposes no stability hypothesis
on the test functions.
