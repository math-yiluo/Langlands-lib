# Continuation and specialization by compact-finite tests

Let \(A_t\) be a family of smooth intertwiners from induction at \(p(t)\)
to induction at \(q(t)\). For fixed exponents \(x,y\) and a smooth vector
\(F\) in the source at \(x\), `pictureCoefficient` is the function
\[
 t\longmapsto L(\iota A_t^{x,y}F),
\]
where `inPicture` gives \(A_t^{x,y}\), \(\iota\) is the target
Hilbert inclusion at \(y\), and \(L\) is a continuous complex linear
functional there. `Tested x y A C` means that these functions have
property \(C\) for every \(K\)-finite \(F\) and every such \(L\).

## Products

The tests of a scalar multiple are obtained by multiplying the scalar
functions. For a composite \(B_t A_t\), `Tested.comp` applies
`inPicture_pairing` of `ArchimedeanPicture` to the second operator
followed by the Hilbert test. If the intermediate inducing representation
is admissible, closure of \(C\) under finite sums and products suffices.
This gives the following applications.

* `comp_line` uses `MeromorphicOn` on a fixed subset of the complex line.
* `comp_meromorphic` uses `IsMeromorphicOn` of
  `Langlands.Analysis.Meromorphic.ScalarIdentity` on a complex normed
  parameter space. The proof restricts both families to the intersection
  of their dense open holomorphy domains, then uses the scalar sum and
  product rules there.
* `comp_analyticAt` transfers analyticity at a point.
* `comp_limit` transfers convergence along a filter to the value at
  a specified parameter. The filter may, for instance, approach the
  parameter through the common regular set.

## Equality

For the several-variable tests, `Tested.eqOn_of_open` continues equality
on \(K\)-finite inputs from a nonempty open set intersected with both
regular sets to the entire common regular set. The proof applies the
scalar meromorphic identity theorem, then separates vectors by the
continuous dual of the Hilbert induction. `Tested.eq_of_limits` uses
the same separation after uniqueness of limits along a nontrivial
filter where the equality holds eventually.

Finally `eq_of_dense_tests` changes the source and target exponents
back to those of the operators. For a topology on the smooth source
in which the \(K\)-finite vectors are dense, equality extends to all
smooth vectors if both operators are continuous into Hilbert induction.
These arguments transfer regularity and equalities given the indicated
tests. They do not construct the integral families, a common denominator
for all their coefficients, or the smooth topology.
