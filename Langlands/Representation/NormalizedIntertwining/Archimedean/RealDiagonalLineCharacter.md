# Central characters from one-dimensional coefficients

`RealDiagonalLineCharacterStatement` treats a real block obtained by
cohomological induction from a parabolic line. The Lie action on this line
factors through the Levi projection. Suppose the chosen paired coordinates
identify the projection with the block diagonal part, the grading decreases
strictly from block to block with these blocks as its fibers, and the diagonal
units in block $i$ act on the line by $c_i$. Then the real block has the
specified infinitesimal character with normalized parameter
$c_{\operatorname{block}(j)}-\rho_j$ in coordinate $j$.
`realDiagonalScalarCharacter` gives $a-\rho_j$ for a block which itself is a
line with common diagonal scalar $a$.

The shared calculation `lineCharacter` works after identifying the complex Lie
algebra with a product of matrix algebras. Every endomorphism of a line is
scalar, so the line has an infinitesimal character. Transport it to the product
and apply `matrixLeviLowestWeight`. Evaluating the resulting covector on a
vector it detects shows that its weight is exactly the list of diagonal
scalars. For the scalar block the proof transports the character back via
the paired coordinates. In the parabolic case `translationLeviUnit` identifies
the diagonal units in the Levi, and the nilradical acts trivially since it is
the kernel of the projection. `blockRealCohomologicalInfinitesimalCharacter`
then computes the ambient character in the given degree.
