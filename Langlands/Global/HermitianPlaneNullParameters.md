# Continuous parameters for shears

Suppose $t+t=1$ in the scalar ring. For a vector $p$ and an arbitrary
algebra element $q$, set

$$r(p,q)=t\,(q-\sigma(q)-P(p,p)).$$

With symmetric diagonal coefficients, this gives
$P(p,p)+r(p,q)+\sigma(r(p,q))=0$. Thus `planeNullParam` defines a shear
in the kernel of `planeNullProjection` with opposite column $(p,r(p,q),1)$.

Multiplication on the left adds $p$ to the first block of the opposite
column. If a kernel element has column $(x,y,1)$, left multiplication by the
shear with parameters $(0,z)$ gives the shear with parameters $(x,y+z)$.
Indeed $r(x,y+z)=y+r(0,z)$ by the column equation, and `planeNull_ext`
identifies the two elements. This allows successive additive reductions of
the two coordinates.

The forward and inverse actions of the shear on each fixed vector are
continuous by the bilinear formula for $P$. The criterion
`continuous_pairingIsometry_family` follows the general linear topology
argument of `HermitianPairingTopology`, reconstructing each endomorphism
from its values on a finite basis. Applying it to the two action formulas
proves continuity of the parameter map in the module topology.
