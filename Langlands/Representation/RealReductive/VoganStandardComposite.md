# Standard induction as one derived right adjoint

For a theta-stable parabolic `Q`, `standardMap` is the composite inclusion
of its parabolic pair into the ambient Harish-Chandra pair. This geometric
map gives a single derived functor description of `Q.IsStandardInduction`.
For a Levi module `W` in `max u v w` and an ambient module `X` of arbitrary
size, `isStandardInduction_iff_derived` identifies the standard induction
predicate with the degree `Q.degree` derived right adjoint predicate for
`standardMap` on `Q.standardInput W`. The latter input includes the prescribed
determinant twist.

The comparison is internal to the pair-module definition of induction.
Resolve the twisted input by injectives and take the right adjoints to the two
restrictions termwise. The first step has cohomology in degree zero given by
the compact finite coinduced module, by its adjunction and
`coinductionZeroCohomology`. Exactness of theta-stable coinduction gives
vanishing in all positive degrees. Consequently `coinductionDegreeZero`
identifies a common output for both constructions.

To pass to arbitrary outputs, `IsDerivedRightAdjointValue.equivalent` first
compares cohomology modules in a common universe. Lifting the identity in
both directions between presentations gives inverse intertwiners by
uniqueness on cohomology. The two cohomology witnesses transport this
equivalence to the specified output spaces. An equivalence on the input
can also be absorbed into the augmentation of a resolution by `change_input`.
The characterization follows by uniqueness for standard induction and for
the single derived right adjoint.
