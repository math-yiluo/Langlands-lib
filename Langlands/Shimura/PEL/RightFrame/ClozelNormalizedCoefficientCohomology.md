# The normalized coefficient cohomology of the selected similitude summand

`clozelNormalizedCoefficient` applies the integral multiplier power
`clozelCoefficientMultiplierExponent e w` to an algebraic coefficient
whose real scalar exponent is `w`. The multiplier is one on the
unitary subgroup, so this normalization preserves the restriction
of the coefficient action. When `e + w` is even, the normalized
coefficient has scalar exponent `−e`.

For a division datum with a selected similitude tensor realization,
`nontrivial_tensorCohomology_clozelNormalizedCoefficient` starts with
a nonzero unitary cohomology class for the restricted archimedean
factor and coefficient, with the coefficient Lie action given by
its unitary differential. The scalar sign proves the parity
condition. The original factor has trivial positive scalar action
in the division case. Its multiplier norm twist has scalar exponent
`e` and the same restricted action.
Thus positive scalars act trivially on the tensor product of the
twisted factor and the normalized coefficient.

The central weight decomposition of the normalized coefficient
gives its Lie generator action as `−e`. The automorphic generator
acts by `e`, so the Lie action on the tensor product is zero as well.
The cohomology comparison
`nontrivial_tensorCohomology_of_unitaryRestriction` then gives a
nonzero class for the actual similitude pair in the same degree.
