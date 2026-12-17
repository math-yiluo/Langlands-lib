# Complex matching along a scalar orbit

`HasScalarOrbitalTransfer` asks that two weighted orbital integrals at a
matrix $x$ agree after both test functions are translated by any common
scalar. It quantifies over regular right-invariant measures on the quotient
by the centralizer of $x$. The weights are fixed throughout the scalar orbit.

At a complex place, `powers_scalar_transfer` proves this property for the
local factors `linearPower` and `targetPowerPullback` at the base change of
a rational $x$ whose $n$-th power is regular semisimple. The second function
applies the convolution power of `radialTarget` to the $n$-th power of the
matrix in complex coordinates, with the normalization $n^{-rj}$ from
`coverPower`. Thus a scalar translate by $a$ on the input side translates
the argument of the target convolution by the image of $a^n$.

The proof uses `HasScalarOrbitalTransfer.of_translate`. Multiplication by a
scalar leaves the centralizer unchanged. Transport the quotient measure
along that equality and apply `scalar_translate` to both integrals. For each
translated element its power is regular semisimple by scalar invariance.
Use `diagonalize_regular_power` and `radial_powers_orbital` for this element.
Both Weyl discriminants are unchanged by the scalar factors, so
`weyl_linearModel` identifies their norms with the original place weights.
The remaining normalization moves inside the target integral by linearity.
