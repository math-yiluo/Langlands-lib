# Matching two Whittaker tests at the central parameter

This lemma concerns the intermediate Whittaker functionals in the
reduction of AGIKMS v3, Theorem 1.8.1, §§2.1–2.3. The parameter is on
a complex line through zero. Different continuation procedures for
the same functional may introduce a scalar depending on the parameter.

`LeviParabolic.TestAlignment` allows identical tests or a comparison
on one vector in the fiber at zero. In the latter case the two values
on that vector must be equal and nonzero. Assume multiplicity one at
zero and simultaneous equivariance with respect to the same character
on a set accumulating at zero. Both tests must be analytic on flat
sections in a neighborhood of zero.

`TestAlignment.ratio` uses a flat picture with regular action to move
both tests to the central space. Equivariance specializes there. On a
ball where both tests are analytic, `RegularSubgroup.proportional`
annuls the two by two minor formed with the chosen vector and any
other vector. Its proof uses analytic division and multiplicity one
at zero. The first test is nonzero on the chosen vector throughout a
smaller neighborhood. Dividing the two evaluations gives an analytic
function with value one at zero. Surjectivity of the flat picture
transfers the resulting equality to every section on each fiber of
that neighborhood.

`CoefficientRelation.align` first uses meromorphic continuation with a
common denominator to obtain a uniform comparison. It then multiplies
the coefficient by the source ratio divided by the target ratio.
`UpToUnit` records the resulting equation on a punctured neighborhood.
Only the target ratio needs to be inverted at this step. No assumption
of a finite nonzero local coefficient at zero is required.
