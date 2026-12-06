# The real scalar sign on the selected similitude summand

`harrisUnitaryScalarSign` is the scalar matrix `-1` in the
unitary compact of the Harris pair. It has trivial adjoint
action on the unitary Lie algebra and its inclusion in the
similitude pair is the scalar similitude `-1`.

The real scalar idele maps into the real similitude factor with
finite component one. For `-1`, the scalar character on the
selected Hilbert summand has value `(-1)^e`, where `e` is the
rational scalar exponent. Its normalization to a unitary
character has the same value there. The joint compact covariance
and an injective Hilbert slice transport this identity to the
archimedean tensor factor.

`ClozelSimilitudeTensorRealization.even_of_tensorCohomology`
assumes a nonzero class of the restricted pair with a coefficient
system whose scalar exponent is `w`. The sign acts on the
coefficient factor by `(-1)^w`. Its trivial adjoint action forces
the product of the two scalar actions to be one, by
`even_clozelCoefficientWeight_of_tensorCohomology`. Thus `e + w`
is even.
