# A regularity test in the two reference tori

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§2.5–6
(pp. 124–125), relates geometric matching on the regular locus to the
existence of a rational diagram. `RegularDiagramFibre` gives a sufficient
test for applying this criterion to a whole fibre. It uses a geometric
lift \(a\) in the reference torus \(T\) and a conjugator \(h\) with
\(\gamma=\operatorname{Int}(h)\xi(a)\). It asks for the **full**
centralizers of \(a\dot\theta\) and \(\xi(a)\) to lie in the images of
the two corresponding reference tori. This test is an input and does
not require a rational lift or rational conjugator.

The two containments imply commutativity because points in a torus
commute. `endoscopic` transports this property to \(\gamma\) by \(h\).
Under `DiagramGeometricClassStatement`, `twisted` then transports it
from \(a\dot\theta\) to every matching \(\delta\). The twisted convention
is \(\delta=g^{-1}(a\dot\theta)g\), so conjugation by \(g\) takes its
centralizer back to the reference centralizer.

With the two chart rationalities, the pinning and the fixed regular
direction, `joins` applies `DiagramExistenceStatement` to this pair.
`GeometricLevi.diagram` uses the result to construct the rational frames
in `DiagramLevi`. It asks for the test only at targets occurring in
the designated coefficient relation and preserves both point maps.
