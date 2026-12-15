# Constructing the evaluations from a Hilbert basis

`hilbertSchmidtEvaluationConverse` proves
`HilbertSchmidtEvaluationConverseStatement`. Choose a Hilbert basis witnessing
the square summability of the image norms. The indices with nonzero images
form a countable set. Use the chosen representatives of these images and
set all the other representative functions identically equal to zero.
Tonelli summation over the countable set gives a finite integral for the
pointwise sum of squared absolute values.

At each point where that sum is finite, take the conjugated values as
Hilbert coordinates and use the duality isometry to obtain a continuous
linear functional. Its squared norm is the sum just computed and its
values on the basis are the chosen representatives. Elsewhere take the
zero functional. The vectors on which this family realizes the operator
almost everywhere form a submodule. This submodule is closed because
$L^2$ convergence gives a subsequence converging almost everywhere, and
at each point the functional is continuous. It contains the basis and
therefore the entire domain.

`IsHilbertSchmidt.evaluationOn` applies the result to a restriction and
precomposes the evaluations with the orthogonal projection onto the
subspace. Thus the evaluations act on the ambient space while representing
the operator on the given subspace.
