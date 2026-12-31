# The unipotent factor of a measured rational pair

For a fixed bounded lift, descendant and ordinary germ transport,
`MeasuredOrbit.FactorAt` expresses the unipotent factor in Arthur's
*A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), (2.4), pp. 27–28. The conversion of a
lift to the orbital basis uses the measure ratio in (1.4), p. 19. The
central-unit stabilizer enters separately in (2.6), p. 30. This is a
derived normalization calculation for *A stable trace formula II. Global
descent* (`arthur-stable-trace-formula-II`), (1.4), pp. 12–13, and (2.8),
p. 25, before regrouping with the full rational component order.

The descendant orbit $y$ has semisimple part one and the prescribed local
unipotent conjugacy class of the rational pair. If $g$ is the raw
coefficient function on the descendant and the orbital measure $n$ has
ratio $r$ to the basis at the label $u$ of $y$, the scalar is

$$
\operatorname{lineScalar}(A_e,u)\,g(y,n)r.
$$

The line scalar describes the transported distribution relative to $A_e$
and is zero off its line. `FactorAt.unique` identifies the two labels of
any two such lifts by the unipotent class theorem. It applies
`UnipotentSeries.RawSource.product_eq` to identify the products $g(y,n)r$.
This uses the raw source conditions, unipotent raw projection, finiteness
of rational unipotent labels at each place and the elliptic inputs on the
descendant.

`PairDescent.factor` starts with the measured ordinary pair formula at an
admissible ambient representative meeting the levels. On matching tests,
let the ambient measure equal $z$ times the descendant measure and let
its ratio to the ambient basis be $c$. The equality of distributions
from `matchesMeasure_iff_smul` gives the line scalar $c/(zr)$, since the
ambient basis vector is nonzero. Consequently the displayed product is
$g(y,n)c/z$. The ambient raw coefficient multiplied by $c$ is the source
semisimple weight times this factor divided by the rational component
stabilizer order. This identity precedes division by the central-unit
stabilizer.
