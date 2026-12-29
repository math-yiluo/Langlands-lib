# The divided-norm logarithm in the smaller Levi

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151, uses the inverse of the torus comparison to transport the Lie parameter. The inclusion in §5.4 (4), p. 153, uses the corresponding vector in a smaller Levi. This module identifies the actual framed torus vector in that Levi.

Fix a rational member $x$ of the rebased stable Lie class and a `TorusAt` for it. Write $W$ for the original connected fixed torus and $j$ for its embedding at $x$. `TorusAt.parameter_eq` proves

$$dj\bigl((dq)^{-1}Y\bigr)=x,$$

where $q:W\to U$ is the fixed-to-quotient isogeny of the frame and $Y$ the original logarithm in the endoscopic torus. The geometric conjugator transports both the torus inclusion and the vector. On the two copies of $W$ its comparison map is the identity. Differentiation gives the equality after extension of scalars and inclusion in the original group. Both maps are injective.

For a `Placement` of a split direction in $W$, the whole torus centralizes that direction. `Placement.torus` factors $j$ through the smaller Levi, and `square` records the composite. Maximality follows from maximality after the closed inclusion. `Placement.parameter_eq` gives the same formula for the smaller vector by injectivity of the differential of the Levi inclusion.

`Placement.full` proves that this torus represents the smaller vector's full centralizer. One inclusion follows from the torus formula. A geometric point fixing the smaller vector maps to a point fixing $x$, hence to a point of $j(W)$. The closed Levi embedding is injective on points, and smoothness of the stabilizer in characteristic zero yields the reverse inclusion on subgroup functors.
