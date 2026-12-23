# Local support of elliptic classes with singular powers

For an archimedean model `p`, `locallyEllipticParameters p F` selects
from `ellipticParameters F` the units whose images are nonsquares in the
model field. This set is empty for a complex model, by algebraic closure.
In a real model it consists of exactly the negative parameters in the
original set, by the square criterion in the real numbers.

`sum_ellipticSingularRoots_signed` evaluates the sum of ordinary regular
terms over elliptic classes with singular powers as a sum over this
smaller parameter set. It assumes the primitive root and even degree
conditions, a family satisfying `MatchesSplitScalar`, signed mass
cancellation and the factorization of the ordinary test with the indicated
infinite source.

The proof starts with `sum_ellipticSingularRoots` from
`KPJointEllipticRoots`. If the parameter is locally a square, a regular
trace-zero representative has split eigenvalues of equal absolute value
in the model. Indeed injectivity of `traceZeroClass` identifies the
parameter with minus the determinant, so twice its square root is a square
root of the discriminant. Apply `hasSplitPower_of_sqrt` with exponent one.
The joint vanishing in `signed_vanishes_splitSource` therefore gives zero
for this term by `HasArchFactor.ellipticTerm_zero`. Removing all such zero
summands gives the stated formula.
