# Group cohomology and direct sums for a finite-orbit Čech cover

Let \(A\) be a representation of \(G\) over \(k\) and \(I\) an index set.
The map `Langlands.Analysis.finsuppGroupCohomologyComparison` sends the
direct sum of copies of \(H^q(G,A)\) to the cohomology of the direct
sum of copies of \(A\). On each summand it is induced by the
coefficient inclusion.

Assume the ordered nerve of the family \(U\) is stable under left
translation, \(U_1\) is nonempty, and only finitely many \(U_g\) meet
\(U_1\). If the augmented Čech complex is exact with coefficients in
both representations, the comparison is bijective in each degree.

The coefficient projections recover the components of a direct sum
class, which proves injectivity. For surjectivity, lift a cohomology
class to an invariant Čech cocycle. Every simplex with first vertex
\(1\) is a tuple of vertices whose opens meet \(U_1\), so there are
finitely many such simplices in any fixed degree. The union of the
supports of the cocycle values on these simplices is finite. Project
the cocycle to these coefficient components and sum their images
under the inclusions. The resulting invariant cocycle agrees with the
original on the simplices with first vertex \(1\), which determine
every invariant cochain. Naturality of the Čech comparison then gives
a direct sum preimage of the original class.
