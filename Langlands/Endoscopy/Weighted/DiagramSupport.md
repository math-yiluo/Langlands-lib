# Testing the diagram locus before constructing a ramified cover

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.6
(p. 125), §5.2 (p. 147) and the start of the proof in §5.4 (p. 152)
use diagrams at two different arguments. The matching condition occurs
at the regular point \(\gamma\). The choice of descent datum occurs at
its prime-to-residue-characteristic part \(\epsilon\).

`DiagramLevi` places each matching pair from the rational Levi rows
in a `DiagramFrame` for a fixed reference and central cocycle. The
target is the image of the endoscopic point in the geometric chart.
This realization is a hypothesis. Given `DiagramRemovalStatement`,
`geometric` forgets the rational frame and gives a `GeometricLevi`,
so the compactness test applies to the same points.

`DiagramJordan` records \(\gamma=u\epsilon=\epsilon u\), compactness,
commutativity of the geometric centralizer, Galois invariance and
topological unipotence of \(u\), and finite order prime to \(p\) of
\(\epsilon\). Under these conditions `of_empty` uses the empty-locus
implication of `DiagramRemovalStatement`. A matching row would give
a point of the empty diagram locus at \(\gamma\), so the conditional
requirement `RamifiedTransfer` holds vacuously.

More generally `removed` keeps the same frame for the two arguments.
It obtains a rational lift \(x\) of \(u\) in the fixed torus \(W\).
Writing \(i:W\to M\) for its inclusion, the twisted point
\(i(x)^{-1}\delta\) joins \(\epsilon\) and has prime-to-\(p\) torsion
coordinate. `ramified` applies the supplied cover construction only to
such data and a conjugate meeting the unit. This leaves both that
construction and the separate support tests for the auxiliary groups
as additional geometric inputs.
