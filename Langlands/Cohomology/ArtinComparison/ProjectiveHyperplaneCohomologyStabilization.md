# The cohomology stabilization in Serre's hyperplane argument

`ProjectiveHyperplaneCohomologyStabilizationStatement` concerns a sequence of
sheaves of vector spaces \(F_m\) on a topological space with maps
\(f_m:F_m\to F_{m+1}\). Assume \(H^1(F_m)\) is finite-dimensional for every
\(m\), and assume \(H^2(\ker f_m)\) and \(H^1(\operatorname{coker} f_m)\) vanish
for all sufficiently large \(m\). Then for all sufficiently large \(m\), the
quotient morphism induces a surjection
\[
  \Gamma(F_{m+1})\longrightarrow\Gamma(\operatorname{coker} f_m).
\]

`projectiveHyperplaneCohomologyStabilization` factors each \(f_m\) into an
epimorphism followed by a monomorphism. The cohomology sequences and the two
vanishings give surjections
\[
 H^1(F_m)\longrightarrow H^1(\operatorname{im} f_m)
          \longrightarrow H^1(F_{m+1}).
\]
The dimensions of the outside terms eventually stabilize, since from the index
where vanishing starts they form a nonincreasing sequence of natural numbers.
The intermediate space is finite-dimensional and the inequalities on either
side give it the same dimension as the outside spaces after stabilization.
Thus the second surjection is injective, so by exactness the connecting map
from \(H^0(\operatorname{coker} f_m)\) is zero. Exactness then gives the
surjection on \(H^0\), which is identified with global sections.

The application in Serre's proof takes \(F_m=F(m)\) for a coherent analytic
sheaf on projective space and \(f_m\) to be multiplication by a linear equation
of a hyperplane. The argument here isolates the cohomology sequences and
dimension stabilization from the geometry of these maps. J.-P. Serre,
*Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6
(1955–1956), n° 16, proof of Lemme 8, p. 26, sequences (5)–(8).
[Numdam](https://www.numdam.org/item/AIF_1956__6__1_0/)
