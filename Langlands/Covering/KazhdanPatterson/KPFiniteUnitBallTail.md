# Finite power classes outside the unit ball

`KPFiniteUnitBallTailStatement` says that for a nonzero degree \(n\), each multiplicative power class admits a representative whose finite power tail is the entire part of the class outside the valuation unit ball.

The proof uses `shellRep` to put the representative's order in \([-n,0)\). The orders in its class differ from that order by integer multiples of \(n\). An element of the class has negative order exactly when its order is at most the representative's order. This is the defining bound for its finite power tail. `units_mem_powerClassSet_iff` identifies membership in a class of nonzero elements with equality in the quotient by \(n\)-th powers.

This follows from the valuation shell decomposition used to define the finite tails. Over a nonarchimedean local field, taking one such representative per power class decomposes the field into a compact valuation unit ball and the corresponding tails.
