# Finite lattice tests on a group scheme product

`ProductTestsStatement` specializes the two-factor Fourier transfer of AGIKMS, Appendix D.3, pp. 184–185, to a product presented by its two projections. This is a derived step toward the ordered packet comparison.

Fix an algebraic closure $K$ of a nonarchimedean local field of characteristic zero and affine group schemes $G,S,H,L,R$ locally of finite type. Let $p:H\to L$ and $q:H\to R$ exhibit the product on points valued in every scheme over the base. There are continuous linear product coordinates $e$ on the Lie algebra of $H$ given by the differentials of $p,q$.

Use kernels $P,J,Q,A,B$ on these five groups for a common unitary additive character. Assume the ordinary context for $G,S,H$ carries roots, `OrdinaryGeometry` for the ordinary datum $D$, compatibility of $P,J,Q$, the ordinary comparison for $P,Q$, and the identity comparison for $Q,Q$. Assume `OrbitalHoweStatement` and `OrbitalBoundStatement`. Let $L,R$ be connected reductive. Require the ambient measure on $H$ to give the product under the projections and the torus measures for $H,L,R$ to be compact normalized. Require the pairing of $Q$ to correspond to the orthogonal sum of those of $A,B$ under $e$.

Under these assumptions `FactorIndex` surjects onto the ordinary rows and `ClassProduct` holds at every such row. The two factor kernels have convergent orbital integrals, and the three families of measured rows have regular points. Equality of the weighted source and tensor target on all indices is equivalent to ordinary matching after pullback by $e$.

For every source lattice coset there is a finite list of target rectangles whose volume columns span the given source column on each finite subset of rows. Coefficients may depend on that subset. For each row and finite sets of source cosets and target rectangles, a common finite combination of volume rows recovers the source Gauss values scaled by $\gamma_P/\gamma_Q$ and the products of factor Gauss values. These integrals use the three individual pairings and self-dual measures.
