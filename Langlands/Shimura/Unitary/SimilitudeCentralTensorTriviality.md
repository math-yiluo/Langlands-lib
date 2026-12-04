# Cancellation of the scalar actions on Harris relative coefficients

The relative coefficient tensor uses automorphic forms of positive
scalar character \(\chi\) at a fixed finite level and algebraic
coefficient vectors of character \(\chi^{-1}\). The diagonal scalar
action on a pure tensor multiplies it by
\(\chi(a)\chi(a)^{-1}=1\).

For the Lie action, take a nonzero automorphic vector and obtain the
derivative \(c\) of \(\chi\) on the real scalar exponential. The scalar
Lie generator acts on the automorphic vector by \(c\). On a coefficient
vector, pair its orbit with an arbitrary linear functional and
multiply the resulting scalar function by \(\chi(e^t)\). This product
is constant. Differentiating with the coefficient exponential jet
gives the action by \(-c\) on the coefficient vector. Thus the two
infinitesimal terms on the tensor cancel. The proof extends the
calculation on pure tensors by linearity.

`levelTensorLieRepresentation` names the Lie action on such a coefficient tensor
for an arbitrary commuting finite action: the Lie action on the fixed vectors of a
compact open subgroup, tensored with a second Lie representation. The relative
cohomology of fixed-character forms at a finite level uses this tensor action.
`automorphicLevelTensor_positiveRealScalar` and
`automorphicLevelTensor_positiveRealScalarLie` state the two cancellations above
for the positive real scalars and their Lie generator.
