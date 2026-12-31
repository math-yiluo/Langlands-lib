# Branch coordinates for the geometric integral locus

Take an indexed orbit family at each place \(i\) and a geometric test \(H_i\)
on the quotient by the full integral subgroup. Replace each place by a
Frobenius cycle of length \(n_i+1\) and impose the cycle test. The integral
points of the resulting adelic quotient are in bijection with families
\[
  (x_{i,j})_{i,\ 0\le j\le n_i},\qquad H_i(x_{i,j}),
  \qquad x_{i,j}= [1] \text{ for all but finitely many } (i,j).
\]
The condition of agreement with the origin is taken in the ambient quotient.
There is no need for the origin to pass every local test.

This is a restriction of `branchEquiv` from `GeometricBranches`. On a
representative, localization at \(i\) followed by `fullCoordinate` at \(j\)
gives the same class as direct evaluation on the branch. By `cycleTest` the
place condition is the conjunction of the tests on those coordinates,
and `familyTest` keeps that predicate unchanged. Thus `integralBranchEquiv`
restricts the equivalence and moves the local membership proofs inside the
tuple. Finally `branchCoset_embed` evaluates translation by an adelic
centralizer element by applying the original local embedding separately to
each entry.
