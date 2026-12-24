# Closed orbits in the skew subspace

`SkewOrbitClosedStatement` concerns a complete finite dimensional normed algebra $A$ over a complete nontrivially normed field $F$ of characteristic zero. Let $\sigma$ be a continuous involution on $A$ fixing $1$ and reversing multiplication. No scalar linearity of $\sigma$ is required.

Suppose a group $H$ acts on a topological space $Y$ with a continuous injection $i:Y\to A$ whose values satisfy $\sigma(i(y))=-i(y)$. A homomorphism $\rho:H\to A^\times$ realizes the action by conjugation. Assume that every unit $g$ sufficiently near $1$ satisfying $\sigma(g)=g^{-1}$ belongs to the image of $\rho$. Then the orbit of any $y$ for which $i(y)$ has a separable annihilating polynomial over $F$ is closed in $Y$.

This gives a sufficient condition for the closed orbit input in `FiberChartStatement`, in particular for skew matrix realizations. The algebraic input is `UnitConjugation.isClosedEmbedding_orbitalPoint_of_separable` for the full unit group. Locally a unit conjugating two skew elements can be corrected to an isometry by taking the square root near $1$ of its product with its adjoint. This is why local coverage of the isometries suffices, and why no global choice of a square root occurs in the statement.
