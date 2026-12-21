# A conjugate square induces a commutative square

Work over a field $k$ with separable closure $E$ and fix presentations
of the algebraic fundamental groups of connected reductive groups.
`ConjugateFactorizationStatement` asserts that a homomorphism $j:P\to J$
maps the chosen maximal torus of $P_E$ into the chosen one of $J_E$
after conjugation by an element of $J(E)$. Every resulting torus map
$q$ computes the induced map by $[\nu]\mapsto[q\circ\nu]$.

Let $i:I\to G$ be another homomorphism, and let $\varphi:P_E\to I_E$
and $\psi:J_E\to G_E$ be isomorphisms for which $\psi j_E$ and
$i_E\varphi$ are conjugate by an element of $G(E)$. Suppose the
equivalences $p,w$ of algebraic fundamental groups for $\varphi,\psi$
respect all torus matchings in the sense of `InnerFundamentalStatement`.
`InnerNaturalityStatement` asserts the factorization result above and
the equality
$$
w\circ\pi_1(j)=\pi_1(i)\circ p.
$$
The assertion uses the matching formulas alone. Inner twists are an
application in which the equivalences also respect Galois actions.

These are auxiliary assertions for the comparison at a rational lift
in Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
§9.6, p. 394. The two homomorphisms there are centralizer inclusions.
Commutativity on character modules makes the comparisons of the dual
centres compatible with the maps between them.
