# Picard torsion of proper curves

`curvePicardTorsionBound` proves `CurvePicardTorsionBoundStatement`.

The normalization calculation concerns a reduced proper scheme of
dimension at most one over an algebraically closed field, and a prime
$\ell$ invertible in the field. The Kummer sequence identifies the
$\ell$-torsion of the Picard group with first étale cohomology with
coefficients in $\mathbf Z/\ell$. The étale normalization sequence
computes its rank using the smooth normalization, the connected
components, and the geometric branch counts. The coherent
normalization sequence computes the arithmetic genus using the same
component terms and the space of sections of the normalization
quotient. The arithmetic and geometric genus bound follows from the
surjection onto the branch residue differences at the closed points.
The same computation shows that the rank equals the sum of the
arithmetic and geometric genera if and only if the diagonal image
condition holds at every nonsmooth closed point. On an affine chart
isolating the point, the condition says that every function on the
normalization whose branch residues agree comes from the chart.

The equality clause of the statement is for a reduced connected proper
curve of dimension one over an algebraically closed field. There it
remains to identify the diagonal image condition at a nonsmooth point
with the multicross condition. The finite normalization quotient is
supported at that point, so localization and completion detect
membership in the normalization image. The completed branch algebra is
a product of formal discs with rational residues. A regular conductor
element identifies the total quotient rings and recovers the branch
product as the integral closure. In that product the diagonal residue
condition says that a section agrees with a base scalar modulo the
Jacobson radical. This identifies the completion with the stated
multicross ring in both directions. The original point is nonsmooth,
so the resulting wedge has at least two branches.
[Stacks Project, Tag 0C20](https://stacks.math.columbia.edu/tag/0C20).
The local inequality and its equality case follow
[Stacks Project, Tag 0C1V](https://stacks.math.columbia.edu/tag/0C1V) and
the equivalence of (1) and (2) in [Stacks Project, Tag 0C1X](https://stacks.math.columbia.edu/tag/0C1X).

Over an arbitrary field, Picard pullback to the algebraic closure is
injective and the arithmetic genus is preserved by flat base change.
Reduction preserves the invertible-prime torsion by étale topological
invariance and can only decrease the arithmetic genus in dimension
at most one. The arithmetic genus of the normalization of that
reduced geometric fibre is precisely the geometric genus used in the
statement. These comparisons give finiteness and the bound over the
original field. [Stacks Project, Tag 0CE6](https://stacks.math.columbia.edu/tag/0CE6)
