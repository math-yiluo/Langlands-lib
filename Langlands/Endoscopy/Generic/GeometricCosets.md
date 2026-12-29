# Finite lattice tests from ordinary geometry

`GeometricCosetsStatement` gives the two finite tests for the two-factor Lie algebra transfer used in the argument of AGIKMS, Appendix D.3, pp. 184–185.

Over a nonarchimedean local field of characteristic zero with algebraic closure $K$, take affine group schemes $G,S,H,L,R$ locally of finite type and kernels $P,J,Q,A,B$ for one unitary additive character. Assume the root condition, `OrdinaryGeometry`, kernel compatibility on $G,S,H$, the ordinary comparison for $P,Q$, the identity comparison for $Q,Q$, Howe finiteness and the orbital integral bound as in `GeometricFactorsStatement`. Assume convergence for $A,B$. The continuous linear product coordinates $e$ for the target Lie algebra must identify its pairing with the orthogonal sum and satisfy `ClassProduct` at each ordinary row.

Enlarge the ordinary rows by all independent choices of rational orbit representatives for the two projected stable classes. The resulting source and factor points are regular. Use measured rows $X,Y,Z$ with ordinary transfer weights on the source and unit weights on the two factors. Equality of $X_i(f)$ and $(Y_i\otimes Z_i)(g)$ for every enlarged row is equivalent to ordinary matching of $f$ and $g\circ e$.

* For any source lattice coset, a single finite list of target rectangles suffices to express the source volumes on every finite subset of rows as a linear combination of products of factor volumes. The coefficients may depend on the subset.
* Given a row and finite lists of source cosets and target rectangles, a single finite linear combination of rows recovers both the source Gauss values scaled by $\gamma_P/\gamma_Q$ and the products of the factor Gauss values from the respective volumes. The Gauss values use the individual self-dual measures and pairing bicharacters.

Relating the ratio to a distinguished transfer weight requires a further normalization argument.
