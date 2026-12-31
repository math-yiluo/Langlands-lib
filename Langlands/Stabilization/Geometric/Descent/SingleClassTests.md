# Evaluating the invariant form at a single rational class

This is a consequence of the invariant elliptic expansion on admissible tests
from James Arthur, *A stable trace formula I. General expansions*, (1.4),
(2.4) and (2.6), in the setting of *A stable trace formula II. Global
descent*, (1.4). The test expansion, support and local variation are inputs.
`RawInvariant.TestAt` also assumes the measure laws at one rational pair
$x$. The raw scalar scales inversely with the measure at each representative
of its simultaneous rational class meeting the levels. For every such
representative the character law holds for some transport from $x$.

Suppose the pair meets the levels, the semisimple weight is nonzero, its
orbital label $e$ is admissible and every contributing row over $e$ belongs
to this class. Given a quotient measure $m$ and a unit $r$ expressing its
orbital integral as $r$ times the basis vector, `TestAt.single` proves

$$
a_{\rm ell}(e)= |U_x|^{-1} f(x,m) r.
$$

Here $U_x$ is the central-unit stabilizer from (2.6). The scalar $f(x,m)$
is the raw coefficient, which in (2.4) includes the semisimple weight and
division by the rational component stabilizer of the unipotent class.
This calculation does not require a formula for that scalar.

Indeed `TestExpansion.atLabel` gives a finite sum with at most one row per
class. A nonempty sum has just one term. Its central-unit stabilizer agrees
with that for $x$, and covariance and inverse scaling give equality of the
raw scalar times the orbital ratio. If the sum is empty then $f(x,m)=0$,
since a nonzero scalar would make the measured row at $x$ contribute,
forcing its class to occur.

For the trivial central quotient, `Isolated.test_coefficient` uses the
isolation of $x$ to put all contributing rows in its class. The central-unit
stabilizer has order one, so the answer is $f(x,m)r$.
