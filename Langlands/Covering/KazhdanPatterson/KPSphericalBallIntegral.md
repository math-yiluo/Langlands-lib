# Truncation on order balls

For an additive Haar measure on a nonarchimedean local field, put
$B_l=\{x:\operatorname{ord}(x)\ge-l\}$ for any integer $l$ and write
$L_l(\phi)$ for the integral over $B_l$. The operation `ballDifference` is
$$
D_l(\phi)=L_{l+n}(\phi)-X L_l(\phi).
$$
The shift by $n$ is designed to cancel a geometric sequence of contributions
from shells spaced $n$ orders apart in a rank-one spherical integral.

The ball is the compact lattice of index parameter $-l$. Translation by
$x\in B_l$ preserves membership by the valuation inequality and negation.
Since every fixed $x$ is eventually in $B_l$, both integrals in $D_l$ are
eventually invariant under that translation. Multiplication by $d$ of order
$e$ carries $B_l$ to $B_{l-e}$. Applying `integral_mul_left_scaling` to
the indicator of the latter ball gives
$D_l(\phi(d\cdot))=q^e D_{l-e}(\phi)$ by the residue absolute value formula.
These are change-of-variables identities for the Lean integral, valid also
with its default value for nonintegrable functions.
