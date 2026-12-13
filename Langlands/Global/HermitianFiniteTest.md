# A compact open test for two Hermitian levels

For a rational algebra $B$ with involution $\sigma$ and symmetric element $a$, `finiteFrameValue` evaluates
$$
Q_a(x,y,z)=\sigma(x)a x+\sigma(y)z+\sigma(z)y
$$
after scalar extension to the finite adeles. The values at $(1,0,0)$ and $(0,1,0)$ are $a$ and zero in this extension. These are the diagonal and isotropic representatives used in the two stabilizer comparisons of Weil, *Sur la formule de Siegel dans la théorie des groupes classiques* (1965), §§53–54, written with a hyperbolic plane.

For a full integral lattice $L$ containing $1$, `frameBox L` is the cube of its finite adelic completion. Both representatives belong to this set, which is compact and open by `isCompact_isOpen_completedIntegralLattice`. The value function is continuous by linearity of the involution and continuity of multiplication in the module topology.

For measures $\nu_i$ on the finite adelic triples, real numbers $m_i$ and a common $c$, `frameWeight` is $(m_i-c)\nu_i(\mathrm{frameBox}\ L)$ as a complex number, using `Measure.real` for the volume. If $Q_a=i$ almost everywhere for $\nu_i$, a nonzero weight gives a point of the box in that fiber. Thus `frameWeight_compact` bounds all contributing finite levels by the compact image of the box. If the two corresponding measures have the indicated representatives in their supports, the open box has positive measure for each. Assuming both box measures are finite, `masses_eq_of_frameWeight_eq_zero` therefore recovers $m_a=m_0=c$ from vanishing of the weights. This argument leaves the choice of fiber measures and the interpretation of the numbers as quotient masses to the application.
