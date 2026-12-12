# The trace of realized coefficients on a geometric point

`RealizedPointCoefficientTraceStatement` compares the categorical trace of
an endomorphism of a realized lisse system on the separably closed point
with the λ-adic trace of its action on sections. The coefficient embedding
carries the latter trace to the scalar endomorphisms of the point unit.

The isomorphism `proEtaleStalkGradeIso` identifies the package's ordinary
derived stalk and graded cohomology with the stalk functor in the comparison
data. This follows from compatibility of bounded constructible pullback with
the ambient derived pullback. At the identity point `proEtaleStalkIdIso`
also uses the identity comparison of ordinary pullback.

`realizedPointCoefficientTrace` obtains finite-dimensionality over the
λ-adic field from the comparison data and the identification of degree-zero
étale cohomology with sections. The stalk comparison at the identity point
and the assumed vanishing of the nonzero stalk grades reduce the
graded-point trace formula to degree zero. Naturality of the degree-zero
isomorphism intertwines the action of the coefficient endomorphism with its
realized action. The trace then agrees by conjugacy and compatibility with
scalar extension.
