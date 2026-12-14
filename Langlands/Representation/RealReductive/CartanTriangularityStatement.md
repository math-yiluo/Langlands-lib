# Detecting triangularity on the Cartan subalgebra

`Langlands.RealReductive.CartanTriangularityStatement R` concerns a root frame for a θ-stable Cartan and a real linear functional $f$ on its labels. The real weight of a basis vector is $f$ applied to its label. An endomorphism $T$ satisfies `FixesModuloPositive` if $Ty-y$ has strictly positive weights for every vector $y$ in the zero **root** space.

* A complex-linear bracket-preserving endomorphism satisfying this test is upper for the weight filtration. Its associated graded map preserves each root space and fixes the zero root space pointwise. This includes functionals for which different roots have the same weight.
* Suppose $f$ separates the labels together with zero, $D$ is the complex adjoint of an element of the Cartan subgroup and $p$ is any invertible upper endomorphism. Then $p D p^{-1}$ satisfies the test, is upper, and has associated graded map $D$.

This is an internal criterion for working with the root gradings in the adjoint flag construction. It follows from the joint eigenvalue equations for the Cartan action and elementary filtered linear algebra.
