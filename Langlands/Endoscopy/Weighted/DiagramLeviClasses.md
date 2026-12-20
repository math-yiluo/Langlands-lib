# Restricting representatives of the transported class to a Levi

Consider the rational classes of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4 (3)–(4), pp. 153–154. Work over a
characteristic zero field $F$ with algebraic closure $K$. In
`DiagramLeviClassesStatement` the smaller group $R$ is `r.group`
and the larger group $H$ is `n.group`. The embedding $i:R\to H$
represents the centralizer of a split subtorus in the connected
reductive group $H$. In the application $H=M_{y\eta y^{-1}}$.

Fix a closed embedding $f:H\hookrightarrow M$ with
$f(H(K))=yNy^{-1}$. The diagram torus in $M_K$ and a full toral
coordinate $z$ on the barred side determine a class $W$ in
$\mathfrak h(F)$ by `transportedDiagramClass`. This uses the change
of cocharacters $e$ realized by a torus isomorphism compatible with
conjugation by $ya$ for some $a\in N$. The assertion gives equality
of the rational loci for all such choices of $e$, including when they
are empty.

Suppose the transported coordinate is regular in $H$. Use any
compatible torus transport for $f\circ i$ to define the smaller
class $V$. The differential $di$ carries $V$ into $W$. At any
$x\in V$ the full $H(F)$-stabilizer of $di(x)$ lies in $i(R(F))$
and pulls back to the $R(F)$-stabilizer of $x$. For a cocharacter
with centralizer $R$ the map `leviClassMap` at $di(x)$ is bijective
on the fixed geometric orbit quotients. In particular applying $di$
to any family of rational orbit representatives for $V$ gives such
a family for $W$.

These are the classes with the central parameter included. In the
notation of `DiagramShiftData`, take
$z$ equal to `diagramSecondCoordinates K L.C (u, v, w)` and the
change of cocharacters equal to `D.inner`. Then the class here is
`stableToralClass n.pin (D.point u v w)`. The shift from the
covering class is the separate comparison in `DiagramLeviShiftStatement`.
