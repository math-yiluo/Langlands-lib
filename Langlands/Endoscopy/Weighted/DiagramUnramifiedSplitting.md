# Geometric torus representatives for the three summands of the inverse

`DiagramUnramifiedSplittingStatement` compares the
[geometric differential](DiagramUnramifiedDifferential.md) with the
[splitting into simply connected and central terms](DiagramCenters.md).
It concerns the chain defining \(j_*\) and formula (1) in Waldspurger,
*A propos du lemme fondamental pondéré tordu*, §5.3, p. 151.

Let \(K=F^{\mathrm{sep}}\). Use an unramified diagram with quotient
torus \(B\) and neutral fixed torus \(W\). Fix Lie data `L` with source
vertex \(m\) and barred ambient vertex \(g\). Require the twist and
projection of the reference coordinates to agree with those of `L.T`.
The statement gives `DiagramUnramifiedCharts`, a pair of isomorphisms
of geometric tori. The first identifies the pinned torus of \(m\)
with \(B_K\) by the inverse of the endoscopic cocharacter coordinates.
The second identifies the pinned torus of \(g\) with \(W_K\) through
their common image in the reference cocharacter lattice. This image
is the fixed lattice, so both isomorphisms come from integral lattice
isomorphisms of split tori.

In any such charts, the two torus inclusions are maximal in the
connected centralizers of \(\epsilon\) and \(\eta\), respectively.
For \(x\) in the first simply connected torus Lie algebra and \(y\)
in the first central Lie algebra, let \(t\) be the tangent vector of \(B\)
given by `diagramFirstCoordinates` and the differential comparison.
Then the two sets `diagramTorusImages` are singletons.

* At `L.sourcePoint x y`, the image is `sourceVector`, the differential
  of the inclusion of \(B\) applied to \(t\).
* For any splitting \((s,z)\), the point of the barred ambient torus
  given by `diagramSecondCoordinates` on \((sx,zy)\) maps to
  `targetVector` in the original group's Lie algebra. This vector
  is obtained by applying the inverse differential to \(t\) and
  including \(W\) into the original group.

Indeed the composite from the barred ambient torus through \(W\) to
\(B\) acts in cocharacter coordinates by the fixed lattice inclusion
followed by projection. By `IsDiagramSplitting` it takes the point with
the three prescribed summands back to the first point. The inverse
differential therefore determines the image uniquely. All vectors in
these equalities are geometric. Rational points in the associated
classes require a separate descent argument.
