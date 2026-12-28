# Stable orbital sums in an inner chart

`StableOrbitStatement` isolates the transversal and measure transport
in Mœglin–Waldspurger, volume I, III.2.4, p. 327, using III.2.3(3).
It applies to the $p$-adic chart of `InnerUntwistingStatement`. The
sequence $G\to H\to D$ is exact in the fppf sense, $D$ is a torus and
$H$ is quasi-split. The chart $j$ identifies $G$ with the fibre above
$d$ and intertwines left and twisted right multiplication. The class
of $d$ generates $D(F)/q(Z(H)(F))$. The inner action of the given
adjoint point defines the automorphism $\theta$.

Take any strongly regular $x$ in this chart with a finite transversal
`T : StableRepresentatives θ x` of its rational orbits in the geometric
class. The points $j(t)$, indexed by $t\in T$, are geometrically
conjugate to $j(x)$, meet every rational orbit in its geometric class,
and meet each exactly once. The assertion describes the ambient
transversal directly on rational points, without choosing centralizer
models for its members.

`MatchedOrbitSum` uses the full rational centralizers $G_t$ and
$H_{j(t)}$ and Borel measures on left coset spaces. For every $t$ the
map induced by $i$ is a measurable equivalence
$e_t:G_t\backslash G(F)\simeq H_{j(t)}\backslash H(F)$. For any
family of quotient measures $\nu_t$ and any complex function $f$ on
$H(F)$ the equality is
$$
\sum_t O_t(f\circ j;\nu_t)
 = \sum_t O_{j(t)}(f;(e_t)_*\nu_t).
$$
Here $O$ is `TwistedSpace.orbitalIntegral`, the integral of the orbit
function with respect to the displayed measure. It uses Lean's total
integral. Convergence, the discriminant factor and the relation to
Haar measures on neutral centralizers are separate questions. The
identification `affineSelfTestIso` puts the rational representatives
on the affine test carrying the $p$-adic topology for integration.
