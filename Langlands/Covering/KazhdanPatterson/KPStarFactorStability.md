# Local stability of a star-sign factor in a fixed root field

`KPStarFactorStabilityStatement` compares individual terms in the product defining the quadratic star sign. Let $F$ and $E$ be nonarchimedean local fields of characteristic different from two, with a continuous algebra map from $F$ to $E$. Suppose polynomials $\psi_i$ of degree $r$ converge coefficientwise to a polynomial $\chi$ of degree $r$ along a filter, and $u_i\to x$ in $E$. Assume

$$
x\ne 0,\qquad y=(-1)^r\chi(-x)/(2x)\ne 0.
$$

Eventually, for every irreducible $Q$ and every $F$-algebra equivalence from $F[X]/(Q)$ to $E$ taking the class of $X$ to $u_i$, `kpStarSignFactor` at $(r,\psi_i,Q)$ equals the Hilbert symbol $(x,y)_E$. The eventual condition is uniform over these choices.

## Proof

`kpQuadraticEntrySign` extends the quadratic symbol by one at zero entries, following `kpStarSignFactor`. Openness of squaring at one implies that all field elements sufficiently near a nonzero element have the same square class. Invariance of the symbol under multiplication of either argument by a square gives local constancy on nonzero pairs. The criterion for a quadratic symbol to equal one in terms of the equation $s^2-at^2=b$ proves invariance under field isomorphisms.

`kpStarSignFactor_eq_entrySign` transports both arguments along the given equivalence. Polynomial evaluation at a varying argument converges by expressing the polynomials as sums over the fixed range of degrees. The second symbol entry therefore converges by the quotient rule for limits. Applying local constancy proves `kpStarFactorStability`.
