# Cycle and boundary tests for a quotient complex

`QuotientCyclesStatement` gives necessary and sufficient conditions for a projected pair $(v,b)$ to be a cycle, and for two projected pairs to differ by a total boundary. Let a group $\Gamma$ with a topology act on abelian groups $A,B$ by automorphisms. Let $d:A\to B$ be equivariant and carry the stable subgroup $N\subset A$ into the stable subgroup $M\subset B$. For $v:\Gamma\to A$ and $b\in B$, the projection is a cycle exactly when the projected cochain is locally constant, $v(\sigma\tau)/(v(\sigma)\sigma v(\tau))\in N$ for all $\sigma,\tau$ and $d(v(\sigma))/(b^{-1}\sigma b)\in M$ for all $\sigma$. The projection of $(v',b')$ is the projection of $(v,b)$ times a boundary exactly when there exists $a\in A$ such that $v'(\sigma)/(v(\sigma)a^{-1}\sigma a)\in N$ for all $\sigma$ and $b'/(b\,d(a))\in M$.

`StableQuotient` records the stable subgroup and induces the quotient action. Its `Differential.complex` is the associated `Principal.TorusComplex` with local constancy imposed on the degree-zero cochain in the quotient. The two tests separate descent of the differential from the calculation of the defects of individual representatives.

The application in twisted transfer is the pair of central quotients in the definition of the geometric class. The two torus cochains can each have nontrivial central defect. The test only uses membership of the combined defect in the subgroup killed by projection. The statement is a group calculation and does not identify a quotient group with the points of an algebraic torus.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 37–39 for the two quotient tori, the differential and the cancellation of the two defects in the relative class.
