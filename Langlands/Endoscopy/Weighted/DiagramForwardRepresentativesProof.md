# Common representatives and the refinement by the covering group

`diagramForwardRepresentatives` proves
[`DiagramForwardRepresentativesStatement`](DiagramForwardRepresentatives.md).
It implements the common choice (3) and its simply connected refinement
in (5)–(6) of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, pp. 153–154.

`diagramForwardRestrictedClasses`, the proof of
[`DiagramForwardRestrictedClassesStatement`](DiagramForwardRestrictedClasses.md),
supplies (4) and the compatible central translations. Among its
clauses are a transport $Z$ of $\bar Z$ to the smaller Levi whose
inclusion $iZ$ is a transport of $\bar Z$ to the larger one, the
inclusion of the smaller covering class in the larger one, the shift
square and the transport of representative families. This
`IdentifiesClasses` conclusion is the first half of the statement. Let
$j$ and $i$ be the covering and ordinary inclusions on Lie algebras, and
$f$ and $d$ the smaller and larger shifts. By `diagramLeviShift`, the
proof of [`DiagramLeviShiftStatement`](DiagramLeviShift.md), applied to
`T.small` with $Z$ and to `D` with $iZ$, the shifts are bijections from
the two covering classes onto $V$ and $W$. Their image sets are
therefore $V$ and $W$, so the transport of representative families in
(4) applies to representatives of $V$ and yields representatives of $W$.

`diagramOrbitRefinement`, the proof of
[`DiagramOrbitRefinementStatement`](DiagramOrbitRefinement.md), on the
smaller side supplies the action, projection and finite families.
Quasi-splitness makes $V$ nonempty. Write any $x\in V$ as $f(y)$ with
$y$ in the smaller covering class. The projection is a left inverse to
$f$, hence sends $x$ to $y$. The shift square $d(j(y))=i(f(y))$ now
shows that the larger shifted image of this projection is $i(x)$.

For each choice of base point in $V$, apply the transport of families
to the projected `lieClassPoint` representatives. The two identities
just proved identify the smaller family with the original one and
the larger family with its inclusion. The remaining claims about
finiteness, transporter injectivity and the representatives on the
cover are precisely those of `diagramOrbitRefinement`. In particular
`scOrbitPoint` acts by the inverse transporter on the left throughout.
