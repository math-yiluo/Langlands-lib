# A logarithm along invertible segments

In a complete real normed algebra let $U$ be the set of elements $a$ for which $1+t(a-1)$ is a unit for every $0\le t\le1$. This open set contains the identity. Define
$$L(a)=\int_0^1(1+t(a-1))^{-1}(a-1)\,dt.$$
This formula integrates the logarithmic derivative along the segment, and makes sense for noncommutative algebras. In Lean the total function `segmentLog` uses `Ring.inverse`. The logarithm identities here apply on `segmentLogDomain`. The construction gives a conjugation-compatible branch for exponential coordinates, as needed when integrating over conjugacy classes.

## Smoothness and exponential identity

The segment condition is open by compactness of the parameter interval and openness of the units. Smoothness of inversion at units and smooth parameter integration give smoothness of $L$ on $U$.

Write $x=a-1$ and let $L(t)$ denote the same integral with upper limit $t$. The integrand values commute pairwise because $x$ and all the inverses of $1+tx$ commute. Pulling left and right multiplication through the interval integral gives commutativity of the values of $L(t)$. For a curve with commuting values one can differentiate its exponential by subtracting the value at the base point and using the derivative of the exponential at zero. Thus $\exp(-L(t))(1+tx)$ has derivative zero on the interior of the interval. Continuity at its endpoints and the fundamental theorem of calculus give $\exp(-L(a))a=1$, where $L(a)$ again denotes the original logarithm. Multiplying on the left by its exponential yields `exp_segmentLog`.

## Changes of coordinates

Real algebra endomorphisms preserve the domain, and continuous ones commute with the logarithm by linearity of the integral and preservation of inverses of units. On `segmentExpDomain`, defined as the image of $U$ under $L$, the logarithm inverts the exponential. In finite dimensions this image is open. Differentiating $\exp\circ L=\mathrm{id}$ gives an injective derivative for $L$, hence a surjective one. The inverse function theorem then gives openness at each point of the image.
