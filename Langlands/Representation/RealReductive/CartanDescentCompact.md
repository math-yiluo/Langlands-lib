# Compact bounds for descent near a normal element

These bounds combine the semisimple selector, compact orbit lifting, polar decomposition and the logarithm estimate in the companion modules. They use the ambient algebra and are independent of any choice of Cartan through $s$.

For $y$ near $s$ commuting with it, suppose $x^{-1}yx$ is in a prescribed compact set. By `CartanDescentPolar` left multiplication by the normal element $s$ is semisimple. Thus `CartanSemisimpleSelector` bounds $x^{-1}sx$ in a compact subset of the algebra. Intersect with the closed level set of the algebra norm at $s$. This preserves the bound by invariance under conjugation, and the level is nonzero, so the intersection consists of units. The embedding of the units and closed embedding of the zero group now give a compact bound in the group.

The minimal polynomial of left multiplication by $s$ is separable and annihilates $s$. Applying `CartanSemisimpleOrbit` in the range of the zero group gives a compact choice of $b$ with $xb^{-1}$ in the centralizer. Multiplying $b$ on the left by the compact representative from `polar_descent` gives the desired bound modulo the connected centralizer.

Finally if $l$ centralizes $s$ and $l^{-1}s\exp(X)l$ belongs to a compact set, left translation by $s^{-1}$ bounds the conjugated exponential. For small $X$, `CartanLogarithmBound` therefore bounds the conjugate of $X$ in a fixed closed ball, compact by finite dimensionality.
