# Rational diagram points and the ambient matching locus

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §§5.1–5.4,
pp. 147–153, considers correspondence in the twisted Levi and then
conjugation by its rational points. See also the diagram conditions in
*L'endoscopie tordue n'est pas si tordue, intégrales orbitales*
(15 May 2006), §3.2, p. 26. The following comparison is derived from
these conditions for a `DiagramLeviModel` over a characteristic-zero
nonarchimedean local field.

Fix a regular row `j` with target `γ = C.target (P.L.q j.val)`.
`O.diagramLocus γ` consists of points admitting a joining diagram.
`GeometricLevi.matchingLocus (C.geometric diagramRemoval) j` is the
image under the Levi inclusion of the chart points satisfying the
geometric matching equation. Neither set records a choice of diagram.

* `diagram_preimage` uses rationality in the diagram to put the point
  in the rational coset. The Levi realization gives a chart preimage
  and diagram removal proves the geometric equation there.
  `diagramPoint` sends the point to its ambient realization by `levelPoint`.
* `geometric_conj` follows by compatibility with both twisted actions.
  The model identifies the rational Levi group with the subgroup `P.M`.
  Surjectivity of this identification and injectivity of the two point
  maps give `conjugate_iff` and then `diagramPoint_conjugate_iff`.
  Thus conjugacy on the ambient image is taken under `P.M`.
* Given a reference pinning and a `RegularDiagramFibre` at `γ`,
  `mem_diagram_iff` recovers a diagram from a geometric pair. The regular
  fibre controls both centralizers, the chart supplies rationality and
  the pinning supplies the fixed regular direction. `RegularDiagramFibre.joins`
  then applies the geometric class and diagram existence theorems.
  This proves surjectivity, and injectivity follows from the Levi
  inclusion on chart preimages. The resulting `diagramEquiv` works
  also for empty loci, giving `diagram_empty_iff`.

For `diagram_representatives` it suffices to assume that the ambient
matching locus is contained in `P.locus j`. Each index `k` in the row
gives the point `C.coordinates.geometric (P.L.p (P.index j k))`.
The row's frame gives membership. Pulling a diagram point back to the
chart and applying the containment gives coverage by the row representatives.
The conjugacy comparison transports coverage and separation, so these
points represent each rational diagram class exactly once. This last
argument needs neither the pinning nor the regular fibre.
