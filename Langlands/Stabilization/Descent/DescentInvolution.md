# Pairings under a based involution

`DescentInvolutionStatement` is a root-theoretic input to the subsystem
exclusions for types $A$ and $D$ in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, III.6.1, pp. 378–379. It isolates
facts about a simple factor which also make sense without the geometric
parameter or the assumption of irreducibility.

Let $P$ be a reduced root datum with finite root index set, a base $B$
whose Cartan matrix is symmetric, and an involution $\sigma$ of the root
indices preserving the base and the pairings. Write
$C(x,y)=\langle\alpha_x,\check\alpha_y\rangle$. The first conclusion
is symmetry of $C$ on all roots. The remaining conclusions depend on
the action on $B$.

* If no simple root is fixed, each fixed root is of the form
  $\alpha_y+\alpha_{\sigma y}$. Its restriction to the fixed torus thus
  admits a half. This is the case of reversal of an even path.
* With at most one fixed simple root, any two fixed roots pair evenly.
  This applies to an odd path with its central vertex fixed.
* If each moved simple root is orthogonal to its mate, the same is true
  for all moved roots. If moreover there is at most one moved pair of
  simple roots, then $C(x,y)+C(x,\sigma y)$ is even for all $x,y$.
  This last condition occurs when the two tips of a fork are exchanged.

These are derived assertions. Symmetry on the simple roots propagates
under simple reflections. In simple coordinates the invariant vectors
have equal coefficients at exchanged vertices, so reduction modulo two
controls the pairings. In particular the form $C(x,\sigma x)$ is even
when all the moved simple pairs are orthogonal. A distinct root in the
same orbit cannot be its negative since the base is preserved. For the
half-root assertion one can descend in height on fixed positive roots.
A simple descent and its distinct mate either commute, allowing both
reflections, or are adjacent, in which case their sum gives the fixed
root. The decomposition transports back through the commuting pair and
is compatible with negation. The module states these assertions.
